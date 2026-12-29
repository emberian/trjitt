import Trjitt.Ir.QuickFrontOps

/-! # Copies of `r10` in `lower`, against main's fold -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mk Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.Rep.off Trjitt.Ir.StackAliasFold.foldBaseOff Trjitt.Ir.StackAliasFold.rep_empty Trjitt.Ir.StackAliasFold.get?_rep
  Trjitt.Ir.StackAliasFold.rep_and Trjitt.Ir.StackAliasFold.rep_kill Trjitt.Ir.StackAliasFold.rep_saved Trjitt.Ir.StackAliasFold.killM
  Trjitt.Ir.StackAliasFold.liveM Trjitt.Ir.StackAliasFold.bit10 Trjitt.Ir.StackAliasFold.offOf Trjitt.Ir.StackAliasFold.setOff
  Trjitt.Ir.StackAliasFold.sumOff Trjitt.Ir.StackAliasFold.fits16 Trjitt.Ir.StackAliasFold.fold_rep Trjitt.Ir.StackAliasFold.bit10_eq
  Trjitt.Ir.StackAliasFold.off_pos Trjitt.Ir.StackAliasFold.AliasEnv.regBit10_facts Trjitt.Ir.StackAliasFold.AliasEnv.fin10_ne_u8 Trjitt.Ir.StackAliasFold.AliasEnv.u16_or_and_right
  Trjitt.Ir.StackAliasFold.AliasEnv.writeRawOff_mask Trjitt.Ir.StackAliasFold.AliasEnv.rawOff_writeRawOff_fin from Trjitt.Ir.StackAliasFold

/-- `m` and `t` say what `e` says. -/
abbrev RelA (m : UInt64) (t : ByteArray) (e : AliasEnv) : Prop := Rep m.toUInt16 t e

theorem u8_lt10 {d : UInt8} (h : d < 10) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 :=
  u8_all (P := fun d => d < 10 → d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) (by decide +kernel) d h

theorem kill16 (m : UInt64) {d : UInt8} (h : d < 10) : (kill m d.toUInt64).toUInt16 = killM m.toUInt16 d := by
  unfold kill killM
  rw [UInt64.toUInt16_and]
  rcases u8_lt10 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem copies16 (m : UInt64) {d : UInt8} (h : d < 10) : (copies m d).toUInt16 = m.toUInt16 ||| bit10 d := by
  unfold copies
  rw [UInt64.toUInt16_or]
  rcases u8_lt10 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bit16 (m : UInt64) {d : UInt8} (h : d < 10) : bit m d.toUInt64 = liveM m.toUInt16 d := by
  unfold bit liveM bit10
  rw [ite_eq_left h]
  have key : ∀ k : Nat, k < 10 → ((m ▷ k.toUInt64 &&& 1 != 0) = m.toBitVec.getLsbD k) ∧ ((m.toUInt16 &&& ((1 : UInt16) ◁ k.toUInt16) != 0) = m.toBitVec.getLsbD k) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    constructor
    · rw [Bool.eq_iff_iff, bne_iff_ne]
      have : (m ▷ k.toUInt64 &&& 1).toNat = (m.toNat / 2 ^ k) % 2 := by
        show (m >>> k.toUInt64 &&& 1).toNat = _
        rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
        rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (Nat.and_one_is_mod _).trans (by rw [Nat.shiftRight_eq_div_pow]; rfl)
      rw [BitVec.getLsbD, show m.toBitVec.toNat = m.toNat from rfl, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      constructor
      · intro h0; have : (m ▷ k.toUInt64 &&& 1).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h); omega
      · intro h1 h0; have := congrArg UInt64.toNat h0; have z : (0 : UInt64).toNat = 0 := rfl; omega
    · rw [Bool.eq_iff_iff, bne_iff_ne]
      have e : m.toBitVec.getLsbD k = m.toUInt16.toBitVec.getLsbD k := by
        show _ = (m.toBitVec.setWidth 16).getLsbD k
        rw [BitVec.getLsbD_setWidth]; simp [show k < 16 by omega]
      rw [e]
      constructor
      · intro h0
        apply Classical.byContradiction
        intro hf
        apply h0
        apply UInt16.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [UInt16.toBitVec_and, BitVec.getLsbD_and]
        by_cases hik : i = k
        · subst hik; rw [Bool.eq_false_iff.mpr hf]; simp
        · have : ((1 : UInt16) ◁ k.toUInt16).toBitVec.getLsbD i = false := by
            have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
            rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl hik)
          rw [this]; simp
      · intro h1 h0
        have := congrArg (fun x : UInt16 => x.toBitVec.getLsbD k) h0
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, h1, Bool.true_and] at this
        rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  have hd := UInt8.lt_iff_toNat_lt.mp h
  obtain ⟨k1, k2⟩ := key d.toNat hd
  have e1 : d.toNat.toUInt64 = d.toUInt64 := UInt64.toNat_inj.mp (by simp [Nat.toUInt64])
  have e2 : d.toNat.toUInt16 = d.toUInt16 := UInt16.toNat_inj.mp (by simp [Nat.toUInt16])
  rw [e1] at k1; rw [e2] at k2
  exact k1.trans k2.symm

/-- `rep_set` for a longer table. -/
theorem rel_set {m : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) (ht : 40 ≤ t.size) {d : UInt8} (hd : d < 10) (v : UInt32) :
    RelA (copies m d) (w32 t (d.toUInt32 ◁ 2) v) (e.set d (Int32.ofUInt32 v)) := by
  have hd' : d.toNat < 10 := UInt8.lt_iff_toNat_lt.mp hd
  unfold RelA
  rw [copies16 m hd]
  have hp : w32 t (d.toUInt32 ◁ 2) v = baWriteU32LE t (4 * d.toNat) v := by unfold w32; exact congrArg (baWriteU32LE t · v) (off_pos d)
  rw [hp]
  unfold AliasEnv.set
  rw [ite_eq_left hd', bit10_eq, Rep.mask h]
  refine Rep.mk (writeRawOff_mask _ _ _ _) fun r hr hb => ?_
  have hw := rawOff_writeRawOff_fin ⟨d.toNat, hd'⟩ ⟨r.toNat, hr⟩ e (m.toUInt16 ||| AliasEnv.regBit10 d) (Int32.ofUInt32 v)
  have hf := regBit10_facts ⟨d.toNat, hd'⟩ ⟨r.toNat, hr⟩
  have tt : ∀ x : UInt8, x.toNat.toUInt8 = x := fun x => UInt8.toNat_inj.mp (Nat.mod_eq_of_lt x.toNat_lt)
  simp only [tt] at hw hf
  by_cases hrd : r = d
  · subst hrd
    rw [hw.1 rfl, baReadU32LE_write_self _ _ _ (by omega)]
  · have hne := fin10_ne_u8 hd' hr (Ne.symm hrd)
    have hn : r.toNat ≠ d.toNat := fun h => hrd (UInt8.toNat_inj.mp h)
    rw [hw.2 hne, baReadU32LE_write_disjoint _ _ _ _ (by omega)]
    refine Rep.off h r hr fun h0 => hb ?_
    rw [u16_or_and_right, h0, (hf.2 hne).1]; decide

/-- The values of the table that the environment does not read may change. -/
theorem rel_table {m : UInt64} {t t' : ByteArray} {e : AliasEnv} (h : RelA m t e) (ht : ∀ i < 10, baReadU32LE t' (4 * i) = baReadU32LE t (4 * i)) : RelA m t' e :=
  Rep.mk (Rep.mask h) fun r hr hb => by rw [ht _ hr]; exact Rep.off h r hr hb

theorem rel_zero (t : ByteArray) : RelA 0 t AliasEnv.empty := rep_empty t
theorem rel_kill {m : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) {d : UInt8} (hd : d < 10) : RelA (kill m d.toUInt64) t (e.kill d) := by
  unfold RelA; rw [kill16 m hd]; exact rep_kill h d
theorem rel_saved {m : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) : RelA (m &&& 0x3C0) t e.killCallerSaved := by
  unfold RelA; rw [UInt64.toUInt16_and]; exact rep_saved h
/-- Only the low bits of the mask count. -/
theorem rel_mask {m m' : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) (hm : m'.toUInt16 = m.toUInt16) : RelA m' t e := by unfold RelA; rw [hm]; exact h

theorem low_or_high (m x : UInt64) : ((m &&& (0xFFFFFFFF : UInt64)) ||| (x ◁ 32)).toUInt16 = m.toUInt16 := by
  apply UInt16.toNat_inj.mp
  have h : ((m &&& (0xFFFFFFFF : UInt64)) ||| (x <<< 32)).toNat % 2 ^ 16 = m.toNat % 2 ^ 16 := by
    rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.testBit_shiftLeft]
    by_cases hi : i < 16
    · simp [hi, show i < 32 by omega, show i < 64 by omega, show ¬ 32 ≤ i by omega]
    · simp [hi]
  exact (UInt64.toNat_toUInt16 _).trans (h.trans (UInt64.toNat_toUInt16 _).symm)

/-! ## Signed numbers in words -/

theorem s32 (u : UInt32) : (Int32.ofUInt32 u).toInt = if u.toNat < 2147483648 then (u.toNat : Int) else (u.toNat : Int) - 4294967296 := by
  show u.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * u.toNat < 4294967296 then (u.toNat : Int) else (u.toNat : Int) - 4294967296) = _
  split <;> split <;> omega

theorem s16 (u : UInt16) : (Int16.ofUInt16 u).toInt = if u.toNat < 32768 then (u.toNat : Int) else (u.toNat : Int) - 65536 := by
  show u.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * u.toNat < 65536 then (u.toNat : Int) else (u.toNat : Int) - 65536) = _
  split <;> split <;> omega

theorem signed_toNat (off : UInt16) : ((signed off).toNat : Int) = (Int16.ofUInt16 off).toInt % 4294967296 := by
  unfold signed
  have h : ∀ x : Int32, (x.toUInt32.toNat : Int) = x.toInt % 4294967296 := by
    intro x
    have h : x.toInt = _ := s32 x.toUInt32
    have := x.toUInt32.toNat_lt
    rw [h]
    split <;> omega
  rw [h, Int16.toInt_toInt32]

end Trjitt.Ir.QuickFront.Fuse
