import Trjitt.Ir.QuickFrontAccess

/-! # Accesses in main's fold -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.foldBaseOff
  Trjitt.Ir.StackAliasFold.liveM Trjitt.Ir.StackAliasFold.bit10 from Trjitt.Ir.StackAliasFold

section
variable {ver : Version} {T : ByteArray} {n q : Nat} {m : UInt64} {t : ByteArray} {e : AliasEnv} {a : Bool}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

theorem width_id {w : UInt8} (h : w < 4) : memWidthToU8 (memWidthOfU8 w) = w :=
  u8_all (P := fun w => w < 4 → memWidthToU8 (memWidthOfU8 w) = w) (by decide +kernel) w h

/-- Whether the access goes to `r10` itself: its base `b` is a copy at a distance that the offset can hold. -/
def Through (m : UInt64) (t : ByteArray) (b : UInt8) (off : UInt16) : Prop :=
  b < 10 ∧ bit m b.toUInt64 = true ∧ r32 t (b.toUInt32 ◁ 2) + signed off + 0x8000 < 0x10000
instance (m t b off) : Decidable (Through m t b off) := by unfold Through; infer_instance
def farOff (t : ByteArray) (b : UInt8) (off : UInt16) : UInt16 := (r32 t (b.toUInt32 ◁ 2) + signed off).toUInt16

theorem fold_through {m : UInt64} {t : ByteArray} {e : AliasEnv} (hr : RelA m t e) {b : UInt8} (hb : b ≤ 10) (off : UInt16) :
    foldBaseOff e b (Int16.ofUInt16 off) = if Through m t b off then some (Int16.ofUInt16 (farOff t b off)) else none := by
  rw [fold_word hr hb]
  by_cases h : Through m t b off
  · rw [ite_eq_left h, ite_eq_left (show _ ∧ _ ∧ _ from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (_ ∧ _ ∧ _) from h)]

theorem i16u (y : UInt16) : (Int16.ofUInt16 y).toUInt16 = y := rfl

theorem slot_load (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 0) :
    slot0 ver T n q = (IrOpView.packLo 7 (subE ver opc) dst src (offT T q) 0, 0) := by
  have ht := ((kindOk ver opc).acc (by rw [k]; decide) he).1
  rw [k, show (0 : UInt8) + 7 = 7 by decide] at ht
  unfold slot0
  simp only [k, h0, ↓reduceIte, show (0 : UInt8) < 2 by decide, head_fields, ht]
theorem slot_store (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 1) :
    slot0 ver T n q = (IrOpView.packLo 8 (subE ver opc) dst src (offT T q) 0, 0) := by
  have ht := ((kindOk ver opc).acc (by rw [k]; decide) he).1
  rw [k, show (1 : UInt8) + 7 = 8 by decide] at ht
  unfold slot0
  simp only [k, h0, ↓reduceIte, show (1 : UInt8) < 2 by decide, head_fields, ht]
theorem slot_storeImm (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 2) :
    slot0 ver T n q = (IrOpView.packLo 9 (subE ver opc) dst 0 (offT T q) 0, (immT T q).toUInt64) := by
  have ht := ((kindOk ver opc).acc (by rw [k]; decide) he).1
  rw [k, show (2 : UInt8) + 7 = 9 by decide] at ht
  unfold slot0
  simp only [k, h0, ↓reduceIte, show ¬ (2 : UInt8) < 2 by decide, head_fields, ht]

theorem step_load (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 0) (hr : RelA m t e) (hd : dst < 10) (hb : src ≤ 10) :
    (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧ RelA (kill m (dst).toUInt64) t (nxt (stepAliasOp ver a e (op0 ver T n q))) ∧
    s1 ver T n a e q = if Through m t src (offT T q) then (IrOpView.packLo 7 (subE ver opc) dst 10 (farOff t src (offT T q)) 0, 0) else slot0 ver T n q := by
  have hs := ((kindOk ver opc).acc (by rw [k]; decide) he).2.1
  have hop : op0 ver T n q = .ldx (memWidthOfU8 (subE ver opc)) dst src (Int16.ofUInt16 (offT T q)) := by
    unfold op0
    rw [slot_load h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo]
  have hf := fold_through hr hb (offT T q)
  unfold s1
  rw [hop]
  simp only [stepAliasOp, hf]
  refine ⟨by trivial, rel_kill hr hd, ?_⟩
  by_cases h : Through m t src (offT T q)
  · simp only [h, ↓reduceIte]
    simp only [Option.map_some, IrOpView.encodeSlot, width_id hs, i16u]
  · simp only [h, ↓reduceIte, Option.map_none]

theorem step_store (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 1) (hr : RelA m t e) (hb : dst ≤ 10) :
    (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧ RelA m t (nxt (stepAliasOp ver a e (op0 ver T n q))) ∧
    s1 ver T n a e q = if Through m t dst (offT T q) then (IrOpView.packLo 8 (subE ver opc) 10 src (farOff t dst (offT T q)) 0, 0) else slot0 ver T n q := by
  have hs := ((kindOk ver opc).acc (by rw [k]; decide) he).2.1
  have hop : op0 ver T n q = .stx (memWidthOfU8 (subE ver opc)) dst src (Int16.ofUInt16 (offT T q)) := by
    unfold op0
    rw [slot_store h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo]
  have hf := fold_through hr hb (offT T q)
  unfold s1
  rw [hop]
  simp only [stepAliasOp, hf]
  refine ⟨by trivial, hr, ?_⟩
  by_cases h : Through m t dst (offT T q)
  · simp only [h, ↓reduceIte]
    simp only [Option.map_some, IrOpView.encodeSlot, width_id hs, i16u]
  · simp only [h, ↓reduceIte, Option.map_none]

theorem step_storeImm (h0 : opc ≠ 0) (he : entryOf ver opc ≠ 0) (k : kindE ver opc = 2) (hr : RelA m t e) (hb : dst ≤ 10) :
    (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧ RelA m t (nxt (stepAliasOp ver a e (op0 ver T n q))) ∧
    s1 ver T n a e q = if Through m t dst (offT T q) then (IrOpView.packLo 9 (subE ver opc) 10 0 (farOff t dst (offT T q)) 0, (immT T q).toUInt64) else slot0 ver T n q := by
  have hs := ((kindOk ver opc).acc (by rw [k]; decide) he).2.1
  have hop : op0 ver T n q = .stImm (memWidthOfU8 (subE ver opc)) dst (Int16.ofUInt16 (offT T q)) (Int32.ofUInt32 (immT T q)) := by
    unfold op0
    rw [slot_storeImm h0 he k]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo, word0_u32]
  have hf := fold_through hr hb (offT T q)
  unfold s1
  rw [hop]
  simp only [stepAliasOp, hf]
  refine ⟨by trivial, hr, ?_⟩
  by_cases h : Through m t dst (offT T q)
  · simp only [h, ↓reduceIte]
    simp only [Option.map_some, IrOpView.encodeSlot, width_id hs, i16u, hi_word]
  · simp only [h, ↓reduceIte, Option.map_none]

end
end Trjitt.Ir.QuickFront.Fuse
