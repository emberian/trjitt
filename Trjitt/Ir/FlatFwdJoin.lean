-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdRecord

/-!
# The facts at the start of a block

`carry` takes the record of one block over, `join` what two records agree on. What holds behind either of the blocks holds with the new record.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

theorem w64_at (t : ByteArray) {a k : UInt32} (v : UInt64) (h : a.toNat + k.toNat < 2 ^ 32) : w64 t (a + k) v = baWriteU64LE t (a.toNat + k.toNat) v := by unfold w64; rw [at_add h]

theorem four_ok (F X : ByteArray) {a p : UInt32} (ha : a.toNat + 64 < 2 ^ 32) (hp : p.toNat + 64 < 2 ^ 32) (h1 : a.toNat + 32 ≤ F.size) (h2 : p.toNat + 32 ≤ X.size) :
    (four F X a p).size = F.size ∧ Copied (four F X a p) a.toNat X p.toNat 32 ∧ ∀ b n, b + n ≤ a.toNat ∨ a.toNat + 32 ≤ b → Copied (four F X a p) b F b n := by
  have e : four F X a p = baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F a.toNat (baReadU64LE X p.toNat)) (a.toNat + 8) (baReadU64LE X (p.toNat + 8))) (a.toNat + 16) (baReadU64LE X (p.toNat + 16)))
      (a.toNat + 24) (baReadU64LE X (p.toNat + 24)) := by
    unfold four
    rw [w64_at (a := a) (k := 24) _ _ (by show _ + 24 < _; omega), w64_at (a := a) (k := 16) _ _ (by show _ + 16 < _; omega), w64_at (a := a) (k := 8) _ _ (by show _ + 8 < _; omega),
      r64_at (p := p) (k := 8) _ (by show _ + 8 < _; omega), r64_at (p := p) (k := 16) _ (by show _ + 16 < _; omega), r64_at (p := p) (k := 24) _ (by show _ + 24 < _; omega)]; rfl
  rw [e]
  refine ⟨by simp, ?_, fun b n hb => ?_⟩
  · have step : ∀ (G : ByteArray) (n : Nat), G.size = F.size → Copied G a.toNat X p.toNat n → n + 8 ≤ 32 →
        Copied (baWriteU64LE G (a.toNat + n) (baReadU64LE X (p.toNat + n))) a.toNat X p.toNat (n + 8) := fun G n hs h hn =>
      ((kept_w64 G (a.toNat + n) a.toNat n _ (by omega)).trans h).join (copied_w64 (by omega) (by omega))
    have k0 := step F 0 rfl (fun j hj => absurd hj (by omega)) (by omega)
    exact step _ 24 (by simp) (step _ 16 (by simp) (step _ 8 (by simp) k0 (by omega)) (by omega)) (by omega)
  · exact (((kept_w64 _ _ b n _ (by omega)).trans (kept_w64 _ _ b n _ (by omega))).trans (kept_w64 _ _ b n _ (by omega))).trans (kept_w64 _ _ b n _ (by omega))

theorem four_if (F X : ByteArray) (z : UInt64) {a p : UInt32} (ha : a.toNat + 64 < 2 ^ 32) (h1 : a.toNat + 32 ≤ F.size) (hz : z ≠ 0 → p.toNat + 64 < 2 ^ 32 ∧ p.toNat + 32 ≤ X.size) :
    ∃ Z, (if z == 0 then F else four F X a p) = Z ∧ Z.size = F.size ∧ (z ≠ 0 → Copied Z a.toNat X p.toNat 32) ∧ ∀ b n, b + n ≤ a.toNat ∨ a.toNat + 32 ≤ b → Copied Z b F b n := by
  by_cases h0 : z = 0
  · exact ⟨F, ite_eq_left (by simp [h0]), rfl, fun h => absurd h0 h, fun b n _ j _ => rfl⟩
  · obtain ⟨s, c, k⟩ := four_ok F X ha (hz h0).1 h1 (hz h0).2
    exact ⟨_, ite_eq_right (by simpa using h0), s, fun _ => c, k⟩

/-- What `rows` writes: the four words, and the rows of those that are not 0. -/
theorem rows_ok (F X : ByteArray) (p : UInt32) (o0 l0 c o l k : UInt64) (hF : 144 ≤ F.size) (hp : p.toNat + 256 < 2 ^ 32) (ho : o ≠ 0 → p.toNat + 80 ≤ X.size) (hl : l ≠ 0 → (rowL p o0).toNat + 32 ≤ X.size)
    (hk : k ≠ 0 → (rowK (rowL p o0) l0).toNat + 32 ≤ X.size) : ∃ F', rows F X p o0 l0 c o l k = F' ∧ F'.size = F.size ∧ r64 F' 0 = c ∧ r64 F' 8 = o ∧ r64 F' 16 = l ∧ r64 F' 24 = k ∧
    (o ≠ 0 → ∀ r < 11, rowD F' 32 r = rowD X (p + 32) r) ∧ (l ≠ 0 → ∀ i < 16, rowX F' 80 i = rowX X (rowL p o0) i) ∧ (k ≠ 0 → ∀ i < 16, rowX F' 112 i = rowX X (rowK (rowL p o0) l0) i) := by
  have pl : (rowL p o0).toNat ≤ p.toNat + 80 := by rw [rowL_nat hp]; split <;> omega
  have pk : (rowK (rowL p o0) l0).toNat ≤ p.toNat + 112 := by rw [rowK_nat (by omega)]; split <;> omega
  have p32 : (p + 32).toNat = p.toNat + 32 := at_add (by show _ + 32 < _; omega)
  let F1 := w64 (w64 (w64 (w64 F 0 c) 8 o) 16 l) 24 k
  have a0 : F1.size = F.size := by show (baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F 0 c) 8 o) 16 l) 24 k).size = _; simp
  have a1 : baReadU64LE F1 0 = c := by
    show baReadU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F 0 c) 8 o) 16 l) 24 k) 0 = _
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by omega)]
  have a2 : baReadU64LE F1 8 = o := by
    show baReadU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F 0 c) 8 o) 16 l) 24 k) 8 = _
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by simp; omega)]
  have a3 : baReadU64LE F1 16 = l := by
    show baReadU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F 0 c) 8 o) 16 l) 24 k) 16 = _
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by simp; omega)]
  have a4 : baReadU64LE F1 24 = k := by
    show baReadU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE (baWriteU64LE F 0 c) 8 o) 16 l) 24 k) 24 = _
    rw [baReadU64LE_write_self _ _ _ (by simp; omega)]
  have e : rows F X p o0 l0 c o l k = rows F X p o0 l0 c o l k := rfl
  conv at e => rhs; dsimp only [rows]
  rw [show w64 (w64 (w64 (w64 F 0 c) 8 o) 16 l) 24 k = F1 from rfl] at e
  clear_value F1
  -- the distances
  have hD : ∃ F2, (if o == 0 then F1 else w64 (w64 (four F1 X 32 (p + 32)) 64 (r64 X (p + 64))) 72 (r64 X (p + 72))) = F2 ∧ F2.size = F.size ∧ (o ≠ 0 → Copied F2 32 X (p.toNat + 32) 48) ∧
      ∀ b n, b + n ≤ 32 → Copied F2 b F1 b n := by
    by_cases h0 : o = 0
    · exact ⟨F1, ite_eq_left (by simp [h0]), a0, fun h => absurd h0 h, fun b n _ j _ => rfl⟩
    · have hx := ho h0
      obtain ⟨s, cc, kk⟩ := four_ok F1 X (a := 32) (p := p + 32) (by decide) (by omega) (by show 32 + 32 ≤ _; omega) (by omega)
      rw [p32] at cc
      refine ⟨_, ite_eq_right (by simpa using h0), by show (baWriteU64LE (baWriteU64LE _ _ _) _ _).size = _; simp [s, a0], fun _ => ?_, fun b n hb => ?_⟩
      · rw [r64_at X (p := p) (k := 64) (by show _ + 64 < _; omega), r64_at X (p := p) (k := 72) (by show _ + 72 < _; omega)]
        have j1 := ((kept_w64 (four F1 X 32 (p + 32)) 64 32 32 (baReadU64LE X (p.toNat + 32 + 32)) (by omega)).trans cc).join (copied_w64 (a' := 64) (by omega) (by omega))
        exact ((kept_w64 _ 72 32 40 (baReadU64LE X (p.toNat + 32 + 40)) (by omega)).trans j1).join (copied_w64 (a' := 72) (by simp; omega) (by omega))
      · exact ((kept_w64 _ 72 b n _ (by omega)).trans (kept_w64 _ 64 b n _ (by omega))).trans (kk b n (by show _ ≤ 32 ∨ _; omega))
  obtain ⟨F2, q2, s2, c2, k2⟩ := hD
  rw [q2] at e
  obtain ⟨F3, q3, s3, c3, k3⟩ := four_if F2 X l (a := 80) (p := rowL p o0) (by decide) (by show 80 + 32 ≤ _; omega) (fun h => ⟨by omega, hl h⟩)
  rw [q3] at e
  obtain ⟨F4, q4, s4, c4, k4⟩ := four_if F3 X k (a := 112) (p := rowK (rowL p o0) l0) (by decide) (by show 112 + 32 ≤ _; omega) (fun h => ⟨by omega, hk h⟩)
  rw [q4] at e
  change ∀ b n, b + n ≤ 80 ∨ 80 + 32 ≤ b → _ at k3
  change ∀ b n, b + n ≤ 112 ∨ 112 + 32 ≤ b → _ at k4
  have keep : ∀ b, b + 8 ≤ 32 → baReadU64LE F4 b = baReadU64LE F1 b := fun b hb =>
    (((k4 b 8 (by omega)).trans (k3 b 8 (by omega))).trans (k2 b 8 (by omega))).r64 (by omega) (by omega)
  refine ⟨F4, e, by omega, (keep 0 (by omega)).trans a1, (keep 8 (by omega)).trans a2, (keep 16 (by omega)).trans a3, (keep 24 (by omega)).trans a4, fun h0 r hr => ?_, fun h0 i hi => ?_, fun h0 i hi => ?_⟩
  · have hx := ho h0
    refine rowD_copied ?_ (by show 32 + 44 ≤ _; omega) (by omega) (by decide) (by omega) hr
    rw [p32]
    exact ((k4 32 44 (by omega)).trans (k3 32 44 (by omega))).trans ((c2 h0).part 0 44 (by omega))
  · have hx := hl h0
    exact rowX_copied ((k4 80 32 (by omega)).trans (c3 h0)) (by show 80 + 32 ≤ _; omega) hx (by decide) (by omega) hi
  · have hx := hk h0
    exact rowX_copied (c4 h0) (by show 112 + 32 ≤ _; omega) hx (by decide) (by omega) hi

/-- `F'` holds the four words and their rows; what the machine has of them behind the block of `p` it has in `F'`. -/
def Starts1 (F F' X : ByteArray) (p : UInt32) : Prop :=
  F'.size = F.size ∧ WfF (r64 F' 0) (r64 F' 8) (r64 F' 16) (r64 F' 24) F' ∧ ∀ cfg vm, InX cfg X p vm → InF cfg (r64 F' 0) (r64 F' 8) (r64 F' 16) (r64 F' 24) F' vm

theorem carry_ok (F X : ByteArray) (p : UInt32) (hF : 144 ≤ F.size) (h : WfX X p) : Starts1 F (carry F X p) X p := by
  obtain ⟨F', e, s, w0, w1, w2, w3, d, x, y⟩ := rows_ok F X p (r64 X (p + 8)) (r64 X (p + 16)) (r64 X p) (r64 X (p + 8)) (r64 X (p + 16)) (r64 X (p + 24)) hF h.lt h.o h.l h.k
  have e : carry F X p = F' := e
  rw [e]
  refine ⟨s, ⟨by omega, ?_⟩, fun cfg vm hx => ?_⟩
  · rw [w0, w1, w2, w3]
    exact h.shape.rows (fun i hi h0 => x (ne_zero_of_nib h0) i hi) (fun i hi h0 => y (ne_zero_of_nib h0) i hi)
  · rw [w0, w1, w2, w3]
    exact Known.rows hx h.shape.o (fun i hi h0 => d (ne_zero_of_nib h0) i hi) (fun i hi h0 => x (ne_zero_of_nib h0) i hi) (fun i hi h0 => y (ne_zero_of_nib h0) i hi)

/-! ## `join` -/

theorem agree4_ok (X : ByteArray) (p q : UInt32) : ∀ (m : Nat) (i : UInt32) (t : UInt64), 11 - i.toNat = m →
    Sub (agree4 X p q i t) t ∧ ∀ r < 11, i ≤ r → nib (agree4 X p q i t) r ≠ 0 → rowD X p r = rowD X q r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i t hm
    rw [agree4]
    split
    · rename_i hi
      have h11 := lt11 hi
      have hi' : i < 16 := lt_trans32 hi (by decide)
      have hn : (i + 1).toNat = i.toNat + 1 := at_add (by show _ + 1 < _; omega)
      obtain ⟨s, a⟩ := ih (11 - (i + 1).toNat) (by omega) (i + 1) (if nib t i != 0 && r32 X (p + ShiftLeft.shiftLeft i (2 : UInt32)) != r32 X (q + ShiftLeft.shiftLeft i (2 : UInt32)) then clr t i else t) rfl
      refine ⟨s.trans ?_, fun r hr hle h0 => ?_⟩
      · split
        · exact clr_sub t hi'
        · exact .refl _
      · by_cases he : r = i
        · subst he
          have := s.ne hi' h0
          rw [this] at h0
          split at h0
          · rw [nib_clr t hi' hi'] at h0; simp at h0
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne, not_and, Decidable.not_not] at hc
            exact hc h0
        · refine a r hr (UInt32.le_iff_toNat_le.mpr ?_) h0
          have := UInt32.le_iff_toNat_le.mp hle; have := u32_ne he; omega
    · rename_i hi
      refine ⟨.refl _, fun r hr hle _ => absurd (UInt32.lt_iff_toNat_lt.mpr ?_) hi⟩
      have := UInt32.le_iff_toNat_le.mp hle; have := UInt32.lt_iff_toNat_lt.mp hr; omega
theorem agree2_ok (X : ByteArray) (p q : UInt32) : ∀ (m : Nat) (i : UInt32) (t : UInt64), 16 - i.toNat = m →
    Sub (agree2 X p q i t) t ∧ ∀ r < 16, i ≤ r → nib (agree2 X p q i t) r ≠ 0 → rowX X p r = rowX X q r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i t hm
    rw [agree2]
    split
    · rename_i hi
      have h11 := lt16 hi
      have hn : (i + 1).toNat = i.toNat + 1 := at_add (by show _ + 1 < _; omega)
      obtain ⟨s, a⟩ := ih (16 - (i + 1).toNat) (by omega) (i + 1) (if nib t i != 0 && r16 X (p + ShiftLeft.shiftLeft i (1 : UInt32)) != r16 X (q + ShiftLeft.shiftLeft i (1 : UInt32)) then clr t i else t) rfl
      refine ⟨s.trans ?_, fun r hr hle h0 => ?_⟩
      · split
        · exact clr_sub t hi
        · exact .refl _
      · by_cases he : r = i
        · subst he
          have := s.ne hi h0
          rw [this] at h0
          split at h0
          · rw [nib_clr t hi hi] at h0; simp at h0
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne, not_and, Decidable.not_not] at hc
            exact hc h0
        · refine a r hr (UInt32.le_iff_toNat_le.mpr ?_) h0
          have := UInt32.le_iff_toNat_le.mp hle; have := u32_ne he; omega
    · rename_i hi
      refine ⟨.refl _, fun r hr hle _ => absurd (UInt32.lt_iff_toNat_lt.mpr ?_) hi⟩
      have := UInt32.le_iff_toNat_le.mp hle; have := UInt32.lt_iff_toNat_lt.mp hr; omega

theorem same_sub (a b : UInt64) : Sub (same a b) a ∧ Sub (same a b) b :=
  ⟨fun i hi => (same_nib a b hi).imp_right (·.1), fun i hi => (same_nib a b hi).imp_right (·.2)⟩
/-- A table that both have, and then only where the rows agree too. -/
theorem agreed4 (X : ByteArray) (p q : UInt32) (a b : UInt64) : ∃ t, (if same a b == 0 then 0 else agree4 X p q 0 (same a b)) = t ∧ Sub t a ∧ Sub t b ∧ ∀ r < 11, nib t r ≠ 0 → rowD X p r = rowD X q r := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨s1, s2⟩ := same_sub a b
  split
  · exact ⟨.zero _, .zero _, fun r _ h => absurd (nib_zero r) h⟩
  · obtain ⟨s, e⟩ := agree4_ok X p q _ 0 (same a b) rfl
    exact ⟨s.trans s1, s.trans s2, fun r hr h => e r hr (UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)) h⟩
theorem agreed2 (X : ByteArray) (p q : UInt32) (a b : UInt64) : ∃ t, (if same a b == 0 then 0 else agree2 X p q 0 (same a b)) = t ∧ Sub t a ∧ Sub t b ∧ ∀ r < 16, nib t r ≠ 0 → rowX X p r = rowX X q r := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨s1, s2⟩ := same_sub a b
  split
  · exact ⟨.zero _, .zero _, fun r _ h => absurd (nib_zero r) h⟩
  · obtain ⟨s, e⟩ := agree2_ok X p q _ 0 (same a b) rfl
    exact ⟨s.trans s1, s.trans s2, fun r hr h => e r hr (UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)) h⟩

theorem Sub.zero_of {t' t : UInt64} (h : Sub t' t) (h0 : t = 0) : ∀ i < 16, nib t' i = 0 := fun i hi => by
  rcases h i hi with e | e
  · exact e
  · rw [e, h0]; exact nib_zero i
theorem Sub.live {t' t : UInt64} (h : Sub t' t) (hz : t = 0 → t' = 0) (h0 : t' ≠ 0) : t ≠ 0 := fun e => h0 (hz e)

theorem same_zero (b : UInt64) : same 0 b = 0 := by unfold same; simp

theorem join_ok (F X : ByteArray) (p q : UInt32) (hF : 144 ≤ F.size) (hp : WfX X p) (hq : WfX X q) : Starts1 F (join F X p q) X p ∧ Starts1 F (join F X p q) X q := by
  obtain ⟨o, eo, op, oq, od⟩ := agreed4 X (p + 32) (q + 32) (r64 X (p + 8)) (r64 X (q + 8))
  obtain ⟨l, el, lp, lq, lx⟩ := agreed2 X (rowL p (r64 X (p + 8))) (rowL q (r64 X (q + 8))) (r64 X (p + 16)) (r64 X (q + 16))
  obtain ⟨k, ek, kp, kq, ky⟩ := agreed2 X (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16))) (rowK (rowL q (r64 X (q + 8))) (r64 X (q + 16))) (r64 X (p + 24)) (r64 X (q + 24))
  obtain ⟨cp, cq⟩ := same_sub (r64 X p) (r64 X q)
  have zo : o ≠ 0 → r64 X (p + 8) ≠ 0 := fun h e => h (by rw [← eo, e, same_zero]; rfl)
  have zl : l ≠ 0 → r64 X (p + 16) ≠ 0 := fun h e => h (by rw [← el, e, same_zero]; rfl)
  have zk : k ≠ 0 → r64 X (p + 24) ≠ 0 := fun h e => h (by rw [← ek, e, same_zero]; rfl)
  obtain ⟨F', e, s, w0, w1, w2, w3, d, x, y⟩ := rows_ok F X p (r64 X (p + 8)) (r64 X (p + 16)) (same (r64 X p) (r64 X q)) o l k hF hp.lt (fun h => hp.o (zo h)) (fun h => hp.l (zl h)) (fun h => hp.k (zk h))
  have e : join F X p q = F' := by rw [← e, ← eo, ← el, ← ek]; rfl
  rw [e]
  unfold Starts1
  rw [w0, w1, w2, w3]
  have shp : Shape (same (r64 X p) (r64 X q)) o l k (rowX F' 80) (rowX F' 112) :=
    (hp.shape.sub cp op lp kp).rows (fun i hi h0 => x (ne_zero_of_nib h0) i hi) (fun i hi h0 => y (ne_zero_of_nib h0) i hi)
  refine ⟨⟨s, ⟨by omega, shp⟩, fun cfg vm h => ?_⟩, ⟨s, ⟨by omega, shp⟩, fun cfg vm h => ?_⟩⟩
  · exact (Known.sub h cp op lp kp).rows shp.o (fun i hi h0 => d (ne_zero_of_nib h0) i hi) (fun i hi h0 => x (ne_zero_of_nib h0) i hi) (fun i hi h0 => y (ne_zero_of_nib h0) i hi)
  · exact (Known.sub h cq oq lq kq).rows shp.o (fun i hi h0 => (d (ne_zero_of_nib h0) i hi).trans (od i hi h0)) (fun i hi h0 => (x (ne_zero_of_nib h0) i hi).trans (lx i hi h0))
      (fun i hi h0 => (y (ne_zero_of_nib h0) i hi).trans (ky i hi h0))

end Trjitt.Ir.FlatOptimizer.Fwd
