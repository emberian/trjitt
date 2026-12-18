import Trjitt.Decompile.SymBits

/-!
# Soundness of the symbolic executor

Part 1: the simplifying constructors preserve evaluation.
-/

namespace Trjitt.Decompile.Sym
open Sbpf
set_option linter.unusedSimpArgs false

theorem bit255 (k : Nat) : (255 : UInt64).toBitVec.getLsbD k = decide (k < 8) := by
  change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD k = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : k < 8
  · simp [h, show k < 64 by omega]
  · simp [h]

theorem shift8 (i : Nat) (h : i < 8) : ((8 * i).toUInt64).toNat = 8 * i := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem toUInt8_bit (x : UInt64) (k : Nat) :
    x.toUInt8.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]

/-- Bit extensionality for 64-bit words. -/
theorem u64_ext {x y : UInt64} (h : ∀ k, k < 64 → x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) :
    x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

theorem bsel_bit (x : UInt64) (i k : Nat) (hi : i < 8) :
    ((x >>> (8 * i).toUInt64) &&& 255).toBitVec.getLsbD k =
      (decide (k < 8) && x.toBitVec.getLsbD (8 * i + k)) := by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_shr_bit _ _ (by rw [shift8 i hi]; omega),
    shift8 i hi, bit255, Bool.and_comm]

theorem bsel_rd (b : ByteArray) (w : MemWidth) (o i : Nat) (hi : i < w.bytes.toNat) :
    (readInput b w o >>> (8 * i).toUInt64) &&& 255 = (b.get! (o + i)).toUInt64 := by
  have hw : w.bytes.toNat ≤ 8 := by cases w <;> decide
  apply u64_ext
  intro k hk
  rw [bsel_bit _ _ _ (by omega), readInput_bit, u8_to64_bit]
  unfold byteBit
  by_cases h : k < 8
  · simp [h, show 8 * i + k < 8 * w.bytes.toNat by omega, show (8 * i + k) / 8 = i by omega,
      show (8 * i + k) % 8 = k by omega]
  · simp [h]

theorem bsel_byte (x : UInt8) : ((x.toUInt64 >>> (8 * 0).toUInt64) &&& 255) = x.toUInt64 := by
  apply u64_ext
  intro k hk
  rw [bsel_bit _ _ _ (by omega), u8_to64_bit]
  by_cases h : k < 8
  · simp [h, hk]
  · simp [h, u8_bit x k (by omega)]

theorem bsel_bsel (x : UInt64) (j : Nat) :
    (((x >>> (8 * j).toUInt64) &&& 255) >>> (8 * 0).toUInt64) &&& 255 =
      (x >>> (8 * j).toUInt64) &&& 255 := by
  apply u64_ext
  intro k hk
  rw [bsel_bit _ _ _ (by omega), show 8 * 0 + k = k by omega]
  generalize (x >>> (8 * j).toUInt64) = y
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, bit255]
  by_cases h : k < 8
  · simp [h]
  · simp [h]

theorem mkBsel_eval (ρ : Env) (i : Nat) (v : E) :
    (mkBsel i v).eval ρ = (E.bsel i v).eval ρ := by
  cases v with
  | k c => rfl
  | rd w o =>
    simp only [mkBsel]
    split
    · rename_i h
      simp only [E.eval]
      rw [bsel_rd _ _ _ _ h]
    · rfl
  | byte j =>
    simp only [mkBsel]
    split
    · rename_i h
      subst h
      simp only [E.eval]
      rw [bsel_byte]
    · rfl
  | bsel j x =>
    simp only [mkBsel]
    split
    · rename_i h
      subst h
      simp only [E.eval]
      rw [bsel_bsel]
    · rfl
  | var _ => rfl
  | cat => rfl
  | alu => rfl
  | endian => rfl

/-! ## Windows -/

theorem window_bit (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) (w : MemWidth) (k : Nat) :
    (readInput (window x0 x1 x2 x3 x4 x5 x6 x7) w 0).toBitVec.getLsbD k =
      (decide (k < 8 * w.bytes.toNat) &&
        ([x0, x1, x2, x3, x4, x5, x6, x7].getD (k / 8) 0).toBitVec.getLsbD (k % 8)) := by
  rw [readInput_bit]
  unfold byteBit
  by_cases h : k < 8 * w.bytes.toNat
  · have hw : w.bytes.toNat ≤ 8 := by cases w <;> decide
    have : k / 8 < 8 := by omega
    simp only [h, decide_true, Bool.true_and, Nat.zero_add]
    generalize k / 8 = j at this
    match j, this with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
  · simp [h]

/-- A read of width `w` only depends on the first `w` bytes of the window. -/
theorem window_congr (w : MemWidth) (x0 x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 : UInt8)
    (h1 : 1 < w.bytes.toNat → x1 = y1) (h2 : 2 < w.bytes.toNat → x2 = y2)
    (h3 : 3 < w.bytes.toNat → x3 = y3) (h4 : 4 < w.bytes.toNat → x4 = y4)
    (h5 : 5 < w.bytes.toNat → x5 = y5) (h6 : 6 < w.bytes.toNat → x6 = y6)
    (h7 : 7 < w.bytes.toNat → x7 = y7) :
    readInput (window x0 x1 x2 x3 x4 x5 x6 x7) w 0 =
      readInput (window x0 y1 y2 y3 y4 y5 y6 y7) w 0 := by
  apply u64_ext
  intro k hk
  rw [window_bit, window_bit]
  by_cases h : k < 8 * w.bytes.toNat
  · simp only [h, decide_true, Bool.true_and]
    have : k / 8 < 8 := by omega
    have hj : k / 8 < w.bytes.toNat := by omega
    generalize k / 8 = j at this hj
    match j, this with
    | 0, _ => rfl
    | 1, _ => simp [h1 hj]
    | 2, _ => simp [h2 hj]
    | 3, _ => simp [h3 hj]
    | 4, _ => simp [h4 hj]
    | 5, _ => simp [h5 hj]
    | 6, _ => simp [h6 hj]
    | 7, _ => simp [h7 hj]
  · simp [h]

theorem readInput_window (b : ByteArray) (w : MemWidth) (o : Nat) :
    readInput b w o = readInput (window (b.get! o) (b.get! (o + 1)) (b.get! (o + 2))
      (b.get! (o + 3)) (b.get! (o + 4)) (b.get! (o + 5)) (b.get! (o + 6)) (b.get! (o + 7))) w 0 := by
  apply u64_ext
  intro k hk
  rw [window_bit, readInput_bit]
  unfold byteBit
  by_cases h : k < 8 * w.bytes.toNat
  · have hw : w.bytes.toNat ≤ 8 := by cases w <;> decide
    have : k / 8 < 8 := by omega
    simp only [h, decide_true, Bool.true_and]
    generalize k / 8 = j at this
    match j, this with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
  · simp [h]

def selByte (v : UInt64) (i : Nat) : UInt8 := ((v >>> (8 * i).toUInt64) &&& 255).toUInt8

theorem widthMask_bit (w : MemWidth) (k : Nat) (hk : k < 64) :
    (widthMask w).toBitVec.getLsbD k = decide (k < 8 * w.bytes.toNat) := by
  cases w
  · change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD k = decide (k < 8)
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hk]
  · change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD k = decide (k < 16)
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hk]
  · change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD k = decide (k < 32)
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hk]
  · change (BitVec.ofNat 64 (2 ^ 64 - 1)).getLsbD k = decide (k < 64)
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem window_sel (v : UInt64) (w : MemWidth) :
    readInput (window (selByte v 0) (selByte v 1) (selByte v 2) (selByte v 3) (selByte v 4)
      (selByte v 5) (selByte v 6) (selByte v 7)) w 0 = v &&& widthMask w := by
  apply u64_ext
  intro k hk
  rw [window_bit, UInt64.toBitVec_and, BitVec.getLsbD_and, widthMask_bit w k hk]
  by_cases h : k < 8 * w.bytes.toNat
  · have : k / 8 < 8 := by omega
    have hsel : ∀ j, j < 8 → ([selByte v 0, selByte v 1, selByte v 2, selByte v 3, selByte v 4,
        selByte v 5, selByte v 6, selByte v 7].getD j 0) = selByte v j := by
      intro j hj
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
    rw [hsel _ this]
    unfold selByte
    rw [toUInt8_bit, bsel_bit _ _ _ this]
    simp [h, show k % 8 < 8 by omega, show 8 * (k / 8) + k % 8 = k by omega]
  · simp [h]

theorem and_all_ones (v : UInt64) : v &&& widthMask .b8 = v := by
  apply u64_ext
  intro k hk
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, widthMask_bit _ k hk]
  simp [show k < 8 * (MemWidth.b8.bytes).toNat by change k < 64; omega]

/-! ## Reassembly -/

theorem pad_eval (ρ : Env) (w : MemWidth) (i : Nat) (e : E) :
    i < w.bytes.toNat → (pad w i e).eval ρ = e.eval ρ := by
  intro h
  simp [pad, h]

theorem cat_pad (ρ : Env) (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) :
    (E.cat w b0 (pad w 1 b1) (pad w 2 b2) (pad w 3 b3) (pad w 4 b4) (pad w 5 b5) (pad w 6 b6)
      (pad w 7 b7)).eval ρ = (E.cat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ := by
  simp only [E.eval]
  exact window_congr w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun h => by rw [pad_eval ρ w 1 b1 h]) (fun h => by rw [pad_eval ρ w 2 b2 h])
    (fun h => by rw [pad_eval ρ w 3 b3 h]) (fun h => by rw [pad_eval ρ w 4 b4 h])
    (fun h => by rw [pad_eval ρ w 5 b5 h]) (fun h => by rw [pad_eval ρ w 6 b6 h])
    (fun h => by rw [pad_eval ρ w 7 b7 h])

theorem catConst_eval (ρ : Env) (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) (x : UInt64)
    (h : catConst w b0 b1 b2 b3 b4 b5 b6 b7 = some x) :
    x = (E.cat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ := by
  unfold catConst at h
  split at h
  · cases h; rfl
  · cases h

theorem pad_same {w : MemWidth} {i : Nat} {a b : E} (h : pad w i a = pad w i b)
    (hi : i < w.bytes.toNat) : a = b := by
  simpa [pad, hi] using h

theorem catBytes_eval (ρ : Env) (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) (o : Nat)
    (h : catBytes w b0 b1 b2 b3 b4 b5 b6 b7 = some o) :
    readInput ρ.input w o = (E.cat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ := by
  unfold catBytes at h
  split at h
  · rename_i o' 
    split at h
    · rename_i c
      cases h
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
      have hb : ∀ j, ((E.byte j).eval ρ).toUInt8 = ρ.input.get! j := fun j => by
        simp [E.eval]
      simp only [E.eval]
      rw [readInput_window, show (ρ.input.get! o).toUInt64.toUInt8 = ρ.input.get! o from hb o]
      apply window_congr
      all_goals intro hi
      · rw [pad_same c1 hi, hb]
      · rw [pad_same c2 hi, hb]
      · rw [pad_same c3 hi, hb]
      · rw [pad_same c4 hi, hb]
      · rw [pad_same c5 hi, hb]
      · rw [pad_same c6 hi, hb]
      · rw [pad_same c7 hi, hb]
    · cases h
  · cases h

theorem catSel_eval (ρ : Env) (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) (v : E)
    (h : catSel w b0 b1 b2 b3 b4 b5 b6 b7 = some v) :
    v.eval ρ &&& widthMask w = (E.cat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ := by
  unfold catSel at h
  split at h
  · rename_i v'
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
      rw [← window_sel]
      simp only [E.eval]
      apply window_congr
      all_goals intro hi
      · rw [selOf_eq c1 hi]; rfl
      · rw [selOf_eq c2 hi]; rfl
      · rw [selOf_eq c3 hi]; rfl
      · rw [selOf_eq c4 hi]; rfl
      · rw [selOf_eq c5 hi]; rfl
      · rw [selOf_eq c6 hi]; rfl
      · rw [selOf_eq c7 hi]; rfl
    · cases h
  · cases h

theorem mkCat_eval (ρ : Env) (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) :
    (mkCat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ = (E.cat w b0 b1 b2 b3 b4 b5 b6 b7).eval ρ := by
  unfold mkCat
  dsimp only
  split
  · rename_i x hx
    rw [← cat_pad]
    exact catConst_eval ρ w _ _ _ _ _ _ _ _ x hx
  split
  · rename_i o ho
    exact catBytes_eval ρ w _ _ _ _ _ _ _ _ o ho
  split
  · rename_i v hv
    have := catSel_eval ρ w _ _ _ _ _ _ _ _ v hv
    split
    · rename_i hw
      subst hw
      rw [← this, and_all_ones]
    · rw [← this]
      rfl
  · exact cat_pad ρ w _ _ _ _ _ _ _ _

end Trjitt.Decompile.Sym
