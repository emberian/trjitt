import Trjitt.Ir.QuickFrontInv

/-! # What the words of a slot look like behind the fold, the frame lowering, and the macros -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- The tag of a conditional or an exit. -/
def ce (t : UInt8) : Bool := (11 ≤ t && t ≤ 14) || t == 18

/-- The first word `w` of the instruction at `q`, by its fields. -/
structure Form (ver : Version) (T : ByteArray) (q : Nat) (w hi : UInt64) (tag sub d s : UInt8) (off : UInt16) : Prop where
  word  : w = IrOpView.packLo tag sub d s off 0
  dle   : tag < 10 → d ≤ 10
  sle   : tag < 10 → s ≤ 10
  acc   : kindE ver (opcT T q) < 3 → tag = kindE ver (opcT T q) + 7 ∧ sub < 4
  other : ¬ kindE ver (opcT T q) < 3 → ¬ tag - 7 < 3
  imm3  : tag = 9 → s = 0
  ends' : (ends (kindE ver (opcT T q)) && opcT T q != 0x05) = ce tag
  le18  : tag ≤ 18
  ne0   : tag ≠ 0
  wide  : tag = 6 ↔ opcT T q = 0x18
  head  : opcT T q = 0xbf ∨ opcT T q = 0x67 ∨ opcT T q = 0x77 → (tag = 1 ∨ tag = 2) ∧ d = regsT T q &&& 15 ∧ d < 10
  bump  : tag = 1 → d = 10 → sub = 0 ∧ opcT T q = 0x07 ∧ regsT T q &&& 15 = 10 ∧ ver.manualStackFrameBump = true
  hi78  : tag = 7 ∨ tag = 8 → hi = 0
  hi91  : tag = 9 ∨ tag = 1 → hi ▷ 32 = 0

theorem z32 : (0 : UInt64) ▷ 32 = 0 := by decide

theorem hi_small (x : UInt32) : x.toUInt64 ▷ 32 = 0 := by
  apply UInt64.toNat_inj.mp
  show (x.toUInt64 >>> 32).toNat = 0
  have := x.toNat_lt
  rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega

theorem le10_and {x : UInt8} (h : x < 10 ∨ x = 10) : x ≤ 10 := by rcases h with h | h; exact le10 h; rw [h]; decide

theorem form (ver : Version) {T : ByteArray} {n q : Nat} (f : Fine ver T n q) (h0 : opcT T q ≠ 0) :
    ∃ tag sub d s off, Form ver T q (slot0 ver T n q).1 (slot0 ver T n q).2 tag sub d s off := by
  have K := kindOk ver (opcT T q)
  have he := f.entry h0
  have hs := f.src.resolve_right h0
  have hd := f.dst
  have hd10 : (regsT T q &&& 15) ≤ 10 := le10_and (by rcases hd with h | h | h; exact .inl h; exact absurd h h0; exact .inr h.1)
  have cases17 : ∀ k : UInt8, k ≤ 16 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 :=
    u8_all (by decide +kernel)
  -- a destination of 10 only where the kinds allow it
  have dlt : kindE ver (opcT T q) ≠ 1 → kindE ver (opcT T q) ≠ 2 → opcT T q ≠ 0x07 → (regsT T q &&& 15) < 10 := fun h1 h2 h3 => by
    rcases hd with h | h | ⟨_, h | h | h⟩
    · exact h
    · exact absurd h h0
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h.1 h3
  have nohead : ∀ {P : Prop}, kindE ver (opcT T q) ≠ 8 → kindE ver (opcT T q) ≠ 11 → kindE ver (opcT T q) ≠ 12 → opcT T q = 0xbf ∨ opcT T q = 0x67 ∨ opcT T q = 0x77 → P := by
    intro P a b c h
    rcases h with h | h | h
    · exact absurd (K.k8.mpr h) a
    · exact absurd (K.k11.mpr h) b
    · exact absurd (K.k12.mpr h) c
  have n18 : kindE ver (opcT T q) ≠ 14 → opcT T q ≠ 0x18 := fun h e => h (K.k14.mpr e)
  rcases cases17 _ K.le16 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
  · obtain ⟨_, a2, _⟩ := K.acc (by rw [k]; decide) he
    rw [slot_load h0 he k]
    exact ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => hs, fun _ => ⟨by rw [k]; rfl, a2⟩, fun h => absurd (by rw [k]; decide) h, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide), fun _ => rfl, fun _ => z32⟩
  · obtain ⟨_, a2, _⟩ := K.acc (by rw [k]; decide) he
    rw [slot_store h0 he k]
    exact ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => hs, fun _ => ⟨by rw [k]; rfl, a2⟩, fun h => absurd (by rw [k]; decide) h, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide), fun _ => rfl, fun _ => z32⟩
  · obtain ⟨_, a2, _⟩ := K.acc (by rw [k]; decide) he
    rw [slot_storeImm h0 he k]
    exact ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => by decide, fun _ => ⟨by rw [k]; rfl, a2⟩, fun h => absurd (by rw [k]; decide) h, fun _ => rfl, by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => hi_small _⟩
  · -- a register or a negation
    have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15) ||| srcIn (if opcT T q &&& 0xF7 == 0x84 || opcT T q == 0x87 then 0 else regsT T q ▷ 4), 0) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (3 : UInt8) < 2 by decide, show ¬ (3 : UInt8) = 2 by decide]
    rw [hw, head_ds]
    have ht : tagE ver (opcT T q) = 1 ∨ tagE ver (opcT T q) = 2 ∨ tagE ver (opcT T q) = 3 ∨ tagE ver (opcT T q) = 4 := by
      rcases K.k3 k with h | h | ⟨h | h, _⟩
      · exact .inr (.inl h.1)
      · exact .inr (.inr (.inr h))
      · exact .inl h
      · exact .inr (.inr (.inl h))
    have hdl := dlt (by rw [k]; decide) (by rw [k]; decide) (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide))
    refine ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => by split; decide; exact hs, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun _ e => absurd (e ▸ hdl) (by decide), fun _ => rfl, fun _ => z32⟩
    all_goals rcases ht with h | h | h | h <;> rw [h] <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k]; rfl)
  · have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15), (immT T q).toUInt64) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (4 : UInt8) < 2 by decide, show ¬ (4 : UInt8) = 2 by decide, show ¬ (4 : UInt8) = 3 by decide]
    rw [hw, head_d]
    have ht : tagE ver (opcT T q) = 1 ∨ tagE ver (opcT T q) = 3 := by rcases K.k4 k with h | h; exact .inl h.1; exact .inr h
    have hdl := dlt (by rw [k]; decide) (by rw [k]; decide) (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide))
    refine ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun _ e => absurd (e ▸ hdl) (by decide), ?_, fun _ => hi_small _⟩
    all_goals rcases ht with h | h <;> rw [h] <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k]; rfl)
  · have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15) ||| srcIn (regsT T q ▷ 4) ||| offIn (offT T q), 0) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (5 : UInt8) < 2 by decide, show ¬ (5 : UInt8) = 2 by decide, show ¬ (5 : UInt8) = 3 by decide, show ¬ (5 : UInt8) = 4 by decide]
    rw [hw, head_fields]
    have ho : (opcT T q != 0x05) = true := bne_iff_ne.mpr fun e => by
      have : kindE ver 0x05 = 7 := by cases ver <;> decide
      rw [e, this] at k; exact absurd k (by decide)
    refine ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => hs, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), ?_, fun _ => rfl, fun _ => z32⟩
    all_goals rcases K.k5 k with h | h <;> rw [h] <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k, ho]; rfl)
  · have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15) ||| offIn (offT T q), (immT T q).toUInt64) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (6 : UInt8) < 2 by decide, show ¬ (6 : UInt8) = 2 by decide, show ¬ (6 : UInt8) = 3 by decide, show ¬ (6 : UInt8) = 4 by decide,
        show ¬ (6 : UInt8) = 5 by decide]
    rw [hw, head_do]
    have ho : (opcT T q != 0x05) = true := bne_iff_ne.mpr fun e => by
      have : kindE ver 0x05 = 7 := by cases ver <;> decide
      rw [e, this] at k; exact absurd k (by decide)
    refine ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), ?_, ?_, fun _ => hi_small _⟩
    all_goals rcases K.k6 k with h | h <;> rw [h] <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k, ho]; rfl)
  · have hw : slot0 ver T n q = (headE ver (opcT T q) ||| (if opcT T q == 0x05 then offIn (offT T q) else 0), 0) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (7 : UInt8) < 2 by decide, show ¬ (7 : UInt8) = 2 by decide, show ¬ (7 : UInt8) = 3 by decide, show ¬ (7 : UInt8) = 4 by decide,
        show ¬ (7 : UInt8) = 5 by decide, show ¬ (7 : UInt8) = 6 by decide]
    have hw2 : (headE ver (opcT T q) ||| (if opcT T q == 0x05 then offIn (offT T q) else 0)) = IrOpView.packLo (tagE ver (opcT T q)) (subE ver (opcT T q)) 0 0 (if opcT T q == 0x05 then offT T q else 0) 0 := by
      rw [← head_o]; split <;> simp only [off0]
    rw [hw, hw2]
    refine ⟨_, _, _, _, _, rfl, fun _ => by decide, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun _ h => absurd h (by decide), fun _ => rfl, fun _ => z32⟩
    all_goals unfold tagE; rcases K.k7 k with ⟨ho, h⟩ | ⟨ho, h⟩ <;> rw [h] <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k, ho]; rfl)
  · have ho := K.k8.mp k
    have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15) ||| srcIn (regsT T q ▷ 4), 0) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (8 : UInt8) < 2 by decide, show ¬ (8 : UInt8) = 2 by decide, show ¬ (8 : UInt8) = 3 by decide, show ¬ (8 : UInt8) = 4 by decide,
        show ¬ (8 : UInt8) = 5 by decide, show ¬ (8 : UInt8) = 6 by decide, show ¬ (8 : UInt8) = 7 by decide]
    rw [hw, head_ds, show tagE ver (opcT T q) = 2 by unfold tagE; rw [K.h8 ho]; rfl]
    have hdl := dlt (by rw [k]; decide) (by rw [k]; decide) (by rw [ho]; decide)
    exact ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => hs, fun h => absurd h (by rw [k]; decide), fun _ => by decide, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, fun _ => ⟨.inr rfl, rfl, hdl⟩, fun h => absurd h (by decide), fun _ => rfl, fun _ => z32⟩
  all_goals
    first
    | -- a constant to a register
      (have hlt : kindE ver (opcT T q) < 13 := by rw [k]; decide
       have hw : slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15), (immT T q).toUInt64) := by
         have ks := u8_all (P := fun k => k < 13 ∧ 8 < k → ¬ k < 2 ∧ ¬ k = 2 ∧ ¬ k = 3 ∧ ¬ k = 4 ∧ ¬ k = 5 ∧ ¬ k = 6 ∧ ¬ k = 7 ∧ ¬ k = 8) (by decide +kernel) _ ⟨hlt, by rw [k]; decide⟩
         unfold slot0; simp only [h0, ks, hlt, ↓reduceIte]
       have ht : tagE ver (opcT T q) = 1 := by
         unfold tagE
         first
         | (rw [K.h9 (K.k9.mp k)]; rfl)
         | (rw [K.h10 (K.k10 k).1]; rfl)
         | (rw [K.h11 (K.k11.mp k)]; rfl)
         | (rw [K.h12 (K.k12.mp k)]; rfl)
       rw [hw, head_d, ht]
       refine ⟨_, _, _, _, _, rfl, fun _ => hd10, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => by decide, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
         ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, fun h => ⟨.inl rfl, rfl, ?_⟩, fun _ e => ?_, fun h => absurd h (by decide), fun _ => hi_small _⟩
       · exact dlt (by rw [k]; decide) (by rw [k]; decide) (by rcases h with h | h | h <;> rw [h] <;> decide)
       · rcases hd with h | h | ⟨_, h | h | h⟩
         · rw [e] at h; exact absurd h (by decide)
         · exact absurd h h0
         · rw [k] at h; exact absurd h (by decide)
         · rw [k] at h; exact absurd h (by decide)
         · exact ⟨by unfold subE; rw [K.h9 h.1]; rfl, h.1, e, h.2⟩)
    | skip
  · -- a call
    have ho := K.k13.mp k
    have hw : ∃ x : Bool, (slot0 ver T n q).1 = if x then 15 else 16 := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (13 : UInt8) < 2 by decide, show ¬ (13 : UInt8) = 2 by decide, show ¬ (13 : UInt8) = 3 by decide, show ¬ (13 : UInt8) = 4 by decide,
        show ¬ (13 : UInt8) = 5 by decide, show ¬ (13 : UInt8) = 6 by decide, show ¬ (13 : UInt8) = 7 by decide, show ¬ (13 : UInt8) = 8 by decide, show ¬ (13 : UInt8) < 13 by decide]
      exact ⟨(regsT T q ▷ 4 == 1 || (regsT T q ▷ 4 != 0 && ver == .v3)), by split <;> rfl⟩
    obtain ⟨x, hw⟩ := hw
    have hw2 : (slot0 ver T n q).1 = IrOpView.packLo (if x then 15 else 16) 0 0 0 0 0 := by rw [hw]; cases x <;> decide
    refine ⟨_, _, _, _, _, hw2, fun _ => by decide, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => ?_, ?_, ?_, ?_, ?_, ⟨?_, fun h => absurd h (n18 (by rw [k]; decide))⟩,
      nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun _ h => absurd h (by decide), ?_, ?_⟩
    all_goals cases x <;> first | decide | exact z32 | (intro h; exact absurd h (by decide)) | (rw [k]; rfl)
  · have ho := K.k14.mp k
    have hw : (slot0 ver T n q).1 = 6 ||| dstIn (regsT T q &&& 15) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (14 : UInt8) < 2 by decide, show ¬ (14 : UInt8) = 2 by decide, show ¬ (14 : UInt8) = 3 by decide, show ¬ (14 : UInt8) = 4 by decide,
        show ¬ (14 : UInt8) = 5 by decide, show ¬ (14 : UInt8) = 6 by decide, show ¬ (14 : UInt8) = 7 by decide, show ¬ (14 : UInt8) = 8 by decide, show ¬ (14 : UInt8) < 13 by decide,
        show ¬ (14 : UInt8) = 13 by decide]
    have hw2 : ((6 : UInt64) ||| dstIn (regsT T q &&& 15)) = IrOpView.packLo 6 0 (regsT T q &&& 15) 0 0 0 := by rw [← pack_fields, src0, off0, or0, or0]; rfl
    exact ⟨_, _, _, _, _, hw.trans hw2, fun _ => hd10, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => by decide, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun _ => ho, fun _ => rfl⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · have ho := K.k15.mp k
    have hw : (slot0 ver T n q).1 = 17 ||| dstIn (if ver == .v3 then regsT T q &&& 15 else if ver == .v2 then regsT T q ▷ 4 else (immT T q).toUInt8 &&& 15) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (15 : UInt8) < 2 by decide, show ¬ (15 : UInt8) = 2 by decide, show ¬ (15 : UInt8) = 3 by decide, show ¬ (15 : UInt8) = 4 by decide,
        show ¬ (15 : UInt8) = 5 by decide, show ¬ (15 : UInt8) = 6 by decide, show ¬ (15 : UInt8) = 7 by decide, show ¬ (15 : UInt8) = 8 by decide, show ¬ (15 : UInt8) < 13 by decide,
        show ¬ (15 : UInt8) = 13 by decide, show ¬ (15 : UInt8) = 14 by decide]
    have hw2 : ∀ r, ((17 : UInt64) ||| dstIn r) = IrOpView.packLo 17 0 r 0 0 0 := fun r => by rw [← pack_fields, src0, off0, or0, or0]; rfl
    refine ⟨_, _, _, _, _, hw.trans (hw2 _), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by rw [k]; decide), fun _ => by decide, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · have hw : (slot0 ver T n q).1 = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15)) + (((immT T q ▷ 5) &&& 3).toUInt64 ◁ 8) := by
      unfold slot0; simp only [k, h0, ↓reduceIte, show ¬ (16 : UInt8) < 2 by decide, show ¬ (16 : UInt8) = 2 by decide, show ¬ (16 : UInt8) = 3 by decide, show ¬ (16 : UInt8) = 4 by decide,
        show ¬ (16 : UInt8) = 5 by decide, show ¬ (16 : UInt8) = 6 by decide, show ¬ (16 : UInt8) = 7 by decide, show ¬ (16 : UInt8) = 8 by decide, show ¬ (16 : UInt8) < 13 by decide,
        show ¬ (16 : UInt8) = 13 by decide, show ¬ (16 : UInt8) = 14 by decide, show ¬ (16 : UInt8) = 15 by decide]
    exact ⟨_, _, _, _, _, hw.trans (endian_word k _), fun _ => hd10, fun _ => by decide, fun h => absurd h (by rw [k]; decide), fun _ => by decide, fun h => absurd h (by decide), by rw [k]; rfl, by decide, by decide,
      ⟨fun h => absurd h (by decide), fun h => absurd h (n18 (by rw [k]; decide))⟩, nohead (by rw [k]; decide) (by rw [k]; decide) (by rw [k]; decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end Trjitt.Ir.QuickFront.Fuse
