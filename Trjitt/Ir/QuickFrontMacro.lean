import Trjitt.Ir.QuickFrontStep
import Trjitt.Ir.QuickFrontLead

/-! # The macros of `lower`, against main's matcher -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-! ## The word of an instruction -/

theorem word_nat (T : ByteArray) (q : Nat) (h : 8 * q + 8 ≤ T.size) :
    (baReadU64LE T (8 * q)).toNat = (opcT T q).toNat + 256 * (regsT T q).toNat + 65536 * (T.get! (8 * q + 2)).toNat + 16777216 * (T.get! (8 * q + 3)).toNat +
      4294967296 * (immT T q).toNat := by
  rw [u64_words T _ h, u32_bytes T _ (by omega)]; rfl

theorem word_fields (T : ByteArray) (q : Nat) (h : 8 * q + 8 ≤ T.size) (hq : q < 2 ^ 27) :
    let w := wordAt T q.toUInt32
    w.toUInt8 = opcT T q ∧ (w ▷ 8) &&& 15 = (regsT T q &&& 15).toUInt64 ∧ (w ▷ 12) &&& 15 = (regsT T q ▷ 4).toUInt64 ∧ w ▷ 32 = (immT T q).toUInt64 := by
  intro w
  have hp : (q.toUInt32 ◁ 3).toNat = 8 * q := by rw [shl3 (by rw [toUInt32_toNat hq]; exact hq), toUInt32_toNat hq]
  have hw : w = baReadU64LE T (8 * q) := congrArg (baReadU64LE T) hp
  have hn := word_nat T q h
  rw [← hw] at hn
  have b0 := (opcT T q).toNat_lt; have b1 := (regsT T q).toNat_lt; have b2 := (T.get! (8 * q + 2)).toNat_lt; have b3 := (T.get! (8 * q + 3)).toNat_lt
  have b4 := (immT T q).toNat_lt
  have a15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  refine ⟨UInt8.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_toUInt8, hn]; omega
  · show ((w >>> 8) &&& 15).toNat = _
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt8.toNat_and, show (8 : UInt64).toNat % 64 = 8 from rfl, show (15 : UInt64).toNat = 15 from rfl,
      show (15 : UInt8).toNat = 15 from rfl, a15, a15, Nat.shiftRight_eq_div_pow, hn]; omega
  · show ((w >>> 12) &&& 15).toNat = (regsT T q >>> 4).toUInt64.toNat
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt8.toNat_shiftRight, show (12 : UInt64).toNat % 64 = 12 from rfl,
      show (15 : UInt64).toNat = 15 from rfl, show (4 : UInt8).toNat % 8 = 4 from rfl, a15, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hn]; omega
  · show (w >>> 32).toNat = _
    rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, hn]; omega

/-! ## Masks -/

theorem mask_pow : ∀ k m : Nat, m < 2 ^ k → m &&& (m + 1) = 0 → ∃ j ≤ k, m + 1 = 2 ^ j := by
  intro k
  induction k with
  | zero => intro m h _; exact ⟨0, Nat.le_refl _, by have : m = 0 := by simpa using h
                                                     subst this; rfl⟩
  | succ k ih =>
    intro m h h0
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · have : m = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit]
        cases i with
        | zero => simp [Nat.testBit_zero, e]
        | succ i =>
          have : (m &&& (m + 1)).testBit (i + 1) = false := by rw [h0, Nat.zero_testBit]
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at this
          rw [Nat.testBit_succ]
          rw [show (m + 1) / 2 = m / 2 by omega, Bool.and_self] at this
          exact this
      subst this; exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
      have ha : a &&& (a + 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have : ((2 * a + 1) &&& (2 * a + 1 + 1)).testBit (i + 1) = false := by rw [h0, Nat.zero_testBit]
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at this
        rw [Nat.testBit_and, Nat.zero_testBit]
        rw [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1 + 1) / 2 = a + 1 by omega] at this
        exact this
      obtain ⟨j, hj, hp⟩ := ih a (by rw [Nat.pow_succ] at h; omega) ha
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ]; omega⟩

theorem maskWidth_eq (m : UInt32) : maskWidth m = maskWidthU32 m := by
  unfold maskWidth maskWidthU32
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have h1 : m.toNat < 2 ^ 30 := by
      have := mt UInt32.le_iff_toNat_le.mpr h1
      have e : (0x40000000 : UInt32).toNat = 2 ^ 30 := rfl
      omega
    have h2 : m.toNat &&& (m.toNat + 1) = 0 := by
      have := congrArg UInt32.toNat h2
      rw [UInt32.toNat_and, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨j, hj, hp⟩ := mask_pow 30 m.toNat h1 h2
    have hm : m = (2 ^ j - 1).toUInt32 := UInt32.toNat_inj.mp (by
      show _ = (2 ^ j - 1) % 2 ^ 32
      have := Nat.pow_le_pow_right (n := 2) (by decide) hj
      omega)
    have hj0 : j ≠ 0 := by rintro rfl; exact h0 hm
    have all : ∀ i : Fin 31, i.val ≠ 0 → (((2 ^ i.val - 1).toUInt32 + 1).toUInt64.log2.toUInt32) = maskWidthU32 (2 ^ i.val - 1).toUInt32 := by decide +kernel
    have := all ⟨j, by omega⟩ hj0
    rw [← hm] at this
    rw [this]
    unfold maskWidthU32
    rw [ite_eq_right]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not]
    refine ⟨⟨h0, ?_⟩, UInt32.toNat_inj.mp ?_⟩
    · intro h; have := UInt32.le_iff_toNat_le.mp h; have e : (0x40000000 : UInt32).toNat = 2 ^ 30 := rfl; omega
    · rw [UInt32.toNat_and, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; exact h2

/-! ## The words of a macro -/

/-- Three slots, a mask: `k` is the kind's number, `sp` the span. -/
def macWord (k sp : UInt8) (d s : UInt8) : UInt64 := IrOpView.packLo 29 k sp (sp ||| (sp ◁ 4)) (d.toUInt16 ||| (s.toUInt16 ◁ 8)) 0

theorem small2 {P : UInt8 → UInt8 → Prop} (h : ∀ d s : Fin 11, P d.val.toUInt8 s.val.toUInt8) {d s : UInt8} (hd : d ≤ 10) (hs : s ≤ 10) : P d s := by
  have e : ∀ x : UInt8, x.toNat.toUInt8 = x := fun x => UInt8.toNat_inj.mp (Nat.mod_eq_of_lt x.toNat_lt)
  have := h ⟨d.toNat, Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.mp hd)⟩ ⟨s.toNat, Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.mp hs)⟩
  simpa only [e] using this

theorem mac_words {d s : UInt8} (hd : d ≤ 10) (hs : s ≤ 10) :
    ((0x22020B1D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40) : UInt64) = macWord 11 2 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (7 ◁ 8) : UInt64) = macWord 7 3 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (8 ◁ 8) : UInt64) = macWord 8 3 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (9 ◁ 8) : UInt64) = macWord 9 3 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (7 ◁ 8) : UInt64) = macWord 7 2 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (8 ◁ 8) : UInt64) = macWord 8 2 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (9 ◁ 8) : UInt64) = macWord 9 2 d s) :=
  small2 (P := fun d s => ((0x22020B1D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40) : UInt64) = macWord 11 2 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (7 ◁ 8) : UInt64) = macWord 7 3 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (8 ◁ 8) : UInt64) = macWord 8 3 d s) ∧
    (((0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (9 ◁ 8) : UInt64) = macWord 9 3 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (7 ◁ 8) : UInt64) = macWord 7 2 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (8 ◁ 8) : UInt64) = macWord 8 2 d s) ∧
    (((0x2202001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40)) ||| (9 ◁ 8) : UInt64) = macWord 9 2 d s)) (by decide +kernel) hd hs

/-- What is read off a macro's word, and the registers it lets go of. -/
theorem mac_read (win10 : Bool) {k sp : UInt8} (hk : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 11) (hsp : sp = 2 ∨ sp = 3) {d s : UInt8} (hd : d ≤ 10) (hs : s ≤ 10) :
    macWord k sp d s ≠ 0 ∧ (macWord k sp d s ▷ 8).toUInt8 = k ∧ (macWord k sp d s ▷ 16).toUInt8 = sp ∧ (macWord k sp d s ▷ 16) &&& 15 = sp.toUInt64 ∧
      evOf win10 (macWord k sp d s) = (none, ~~~((1 : UInt32) ◁ d.toUInt32)) := by
  revert d s
  have : ∀ (win10 : Bool), ∀ k ∈ [(7 : UInt8), 8, 9, 11], ∀ sp ∈ [(2 : UInt8), 3], ∀ d s : Fin 11,
      macWord k sp d.val.toUInt8 s.val.toUInt8 ≠ 0 ∧ (macWord k sp d.val.toUInt8 s.val.toUInt8 ▷ 8).toUInt8 = k ∧ (macWord k sp d.val.toUInt8 s.val.toUInt8 ▷ 16).toUInt8 = sp ∧
      (macWord k sp d.val.toUInt8 s.val.toUInt8 ▷ 16) &&& 15 = sp.toUInt64 ∧
      evOf win10 (macWord k sp d.val.toUInt8 s.val.toUInt8) = (none, ~~~((1 : UInt32) ◁ d.val.toUInt8.toUInt32)) := by decide +kernel
  intro d s hd hs
  exact small2 (P := fun d s => macWord k sp d s ≠ 0 ∧ (macWord k sp d s ▷ 8).toUInt8 = k ∧ (macWord k sp d s ▷ 16).toUInt8 = sp ∧ (macWord k sp d s ▷ 16) &&& 15 = sp.toUInt64 ∧
      evOf win10 (macWord k sp d s) = (none, ~~~((1 : UInt32) ◁ d.toUInt32)))
    (this win10 k (by rcases hk with rfl | rfl | rfl | rfl <;> simp) sp (by rcases hsp with rfl | rfl <;> simp)) hd hs

theorem mac_encode (d s : UInt8) (a0 a1 : UInt32) :
    (IrOpView.macroOp .leaImm64 2 2 2 d s 0 0 a0 a1).encodeSlot = (macWord 11 2 d s, IrOpView.packHi a0 a1) ∧
    (∀ sp, sp = 2 ∨ sp = 3 → (IrOpView.macroOp .zextShift64 sp sp sp d s 0 0 a0 a1).encodeSlot = (macWord 7 sp d s, IrOpView.packHi a0 a1) ∧
      (IrOpView.macroOp .sextShift64 sp sp sp d s 0 0 a0 a1).encodeSlot = (macWord 8 sp d s, IrOpView.packHi a0 a1) ∧
      (IrOpView.macroOp .ubfx64 sp sp sp d s 0 0 a0 a1).encodeSlot = (macWord 9 sp d s, IrOpView.packHi a0 a1)) := by
  refine ⟨rfl, ?_⟩
  rintro sp (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩

end Trjitt.Ir.QuickFront.Fuse
