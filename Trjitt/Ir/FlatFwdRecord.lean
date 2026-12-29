-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdBytes
import Trjitt.Ir.FlatFwdFrame

/-!
# Facts in the record `F` and in the list `X`

`leave` writes what a block leaves, `carry` and `join` read it at the start of another. `InF` says that the machine has the facts of `F`, `InX` those of a record in `X`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

def InF (cfg : AgaveConfig) (c o l k : UInt64) (F : ByteArray) (vm : VmState) : Prop := Known cfg c o l k (rowD F 32) (rowX F 80) (rowX F 112) vm
structure WfF (c o l k : UInt64) (F : ByteArray) : Prop where
  size  : 144 ≤ F.size
  shape : Shape c o l k (rowX F 80) (rowX F 112)

/-- The three rows of the record at `p`. -/
abbrev xD (X : ByteArray) (p : UInt32) : UInt32 → UInt32 := rowD X (p + 32)
abbrev xL (X : ByteArray) (p : UInt32) : UInt32 → UInt16 := rowX X (rowL p (r64 X (p + 8)))
abbrev xK (X : ByteArray) (p : UInt32) : UInt32 → UInt16 := rowX X (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16)))

def InX (cfg : AgaveConfig) (X : ByteArray) (p : UInt32) (vm : VmState) : Prop :=
  Known cfg (r64 X p) (r64 X (p + 8)) (r64 X (p + 16)) (r64 X (p + 24)) (xD X p) (xL X p) (xK X p) vm
structure WfX (X : ByteArray) (p : UInt32) : Prop where
  lt    : p.toNat + 256 < 2 ^ 32
  size  : p.toNat + 32 ≤ X.size
  o     : r64 X (p + 8) ≠ 0 → p.toNat + 80 ≤ X.size
  l     : r64 X (p + 16) ≠ 0 → (rowL p (r64 X (p + 8))).toNat + 32 ≤ X.size
  k     : r64 X (p + 24) ≠ 0 → (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16))).toNat + 32 ≤ X.size
  shape : Shape (r64 X p) (r64 X (p + 8)) (r64 X (p + 16)) (r64 X (p + 24)) (xL X p) (xK X p)

/-! ## Addresses -/

theorem at_add {p k : UInt32} (h : p.toNat + k.toNat < 2 ^ 32) : (p + k).toNat = p.toNat + k.toNat := SlabCursor.u32_add_toNat h
theorem shl2_nat {i : UInt32} (h : i < 16) : (HShiftLeft.hShiftLeft i (2 : UInt32)).toNat = 4 * i.toNat := by
  have h := lt16 h
  rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftLeft_eq]; omega
theorem shl1_nat {i : UInt32} (h : i < 16) : (HShiftLeft.hShiftLeft i (1 : UInt32)).toNat = 2 * i.toNat := by
  have h := lt16 h
  rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftLeft_eq]; omega
theorem rowD_at (t : ByteArray) {a r : UInt32} (h : a.toNat + 64 < 2 ^ 32) (hr : r < 16) : rowD t a r = baReadU32LE t (a.toNat + 4 * r.toNat) := by
  have := lt16 hr
  unfold rowD FlatOptimizer.r32; rw [at_add (by rw [shl2_nat hr]; omega), shl2_nat hr]
theorem rowX_at (t : ByteArray) {a r : UInt32} (h : a.toNat + 64 < 2 ^ 32) (hr : r < 16) : rowX t a r = baReadU16LE t (a.toNat + 2 * r.toNat) := by
  have := lt16 hr
  unfold rowX FlatOptimizer.r16; rw [at_add (by rw [shl1_nat hr]; omega), shl1_nat hr]
theorem lt11 {r : UInt32} (h : r < 11) : r.toNat < 11 := UInt32.lt_iff_toNat_lt.mp h

theorem rowL_nat {p : UInt32} (h : p.toNat + 256 < 2 ^ 32) (o : UInt64) : (rowL p o).toNat = if o = 0 then p.toNat + 32 else p.toNat + 80 := by
  unfold rowL
  by_cases h0 : o = 0
  · rw [ite_eq_left (by simp [h0]), ite_eq_left h0, at_add (by show _ + 32 < _; omega)]; rfl
  · rw [ite_eq_right (by simpa using h0), ite_eq_right h0, at_add (by show _ + 80 < _; omega)]; rfl
theorem rowK_nat {q : UInt32} (h : q.toNat + 32 < 2 ^ 32) (l : UInt64) : (rowK q l).toNat = if l = 0 then q.toNat else q.toNat + 32 := by
  unfold rowK
  by_cases h0 : l = 0
  · rw [ite_eq_left (by simp [h0]), ite_eq_left h0]
  · rw [ite_eq_right (by simpa using h0), ite_eq_right h0, at_add (by show _ + 32 < _; omega)]; rfl

theorem rowD_copied {t' t : ByteArray} {a' a : UInt32} (h : Copied t' a'.toNat t a.toNat 44) (h1 : a'.toNat + 44 ≤ t'.size) (h2 : a.toNat + 44 ≤ t.size) (l1 : a'.toNat + 64 < 2 ^ 32) (l2 : a.toNat + 64 < 2 ^ 32)
    {r : UInt32} (hr : r < 11) : rowD t' a' r = rowD t a r := by
  have hr' : r < 16 := lt_trans32 hr (by decide)
  have := lt11 hr
  rw [rowD_at _ l1 hr', rowD_at _ l2 hr']
  exact (h.part (4 * r.toNat) 4 (by omega)).r32 (by omega) (by omega)
theorem rowX_copied {t' t : ByteArray} {a' a : UInt32} (h : Copied t' a'.toNat t a.toNat 32) (h1 : a'.toNat + 32 ≤ t'.size) (h2 : a.toNat + 32 ≤ t.size) (l1 : a'.toNat + 64 < 2 ^ 32) (l2 : a.toNat + 64 < 2 ^ 32)
    {r : UInt32} (hr : r < 16) : rowX t' a' r = rowX t a r := by
  have := lt16 hr
  rw [rowX_at _ l1 hr, rowX_at _ l2 hr]
  exact (h.part (2 * r.toNat) 2 (by omega)).r16 (by omega) (by omega)

/-! ## Other rows with the same entries -/

section
variable {cfg : AgaveConfig} {c o l k : UInt64} {d d' : UInt32 → UInt32} {x y x' y' : UInt32 → UInt16} {vm : VmState}

theorem ne_zero_of_nib {t : UInt64} {i : UInt32} (h : nib t i ≠ 0) : t ≠ 0 := fun e => h (by rw [e]; exact nib_zero i)

theorem Known.rows (h : Known cfg c o l k d x y vm) (ho : Regs o) (hd : ∀ r < 11, nib o r ≠ 0 → d' r = d r) (hx : ∀ i < 16, nib l i ≠ 0 → x' i = x i) (hy : ∀ i < 16, nib k i ≠ 0 → y' i = y i) :
    Known cfg c o l k d' x' y' vm where
  copy := h.copy
  dist r hr h0 := by rw [hd r (ho r hr h0).1 h0]; exact h.dist r hr h0
  load i hi h0 := by rw [hx i hi h0]; exact h.load i hi h0
  store i hi h0 := by rw [hy i hi h0]; exact h.store i hi h0
theorem Shape.rows (h : Shape c o l k x y) (hx : ∀ i < 16, nib l i ≠ 0 → x' i = x i) (hy : ∀ i < 16, nib k i ≠ 0 → y' i = y i) : Shape c o l k x' y' :=
  ⟨h.c, h.o, fun i hi h0 => by rw [hx i hi h0]; exact h.l i hi h0, fun i hi h0 => by rw [hy i hi h0]; exact h.k i hi h0⟩
end

/-! ## `leave` -/

theorem r64_at (t : ByteArray) {p k : UInt32} (h : p.toNat + k.toNat < 2 ^ 32) : r64 t (p + k) = baReadU64LE t (p.toNat + k.toNat) := by unfold r64; rw [at_add h]

/-- Six words appended, and four. -/
theorem add4 (X F : ByteArray) (a : Nat) (h : a + 32 ≤ F.size) :
    let X' := add (add (add (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))) (baReadU64LE F (a + 16))) (baReadU64LE F (a + 24))
    X'.size = X.size + 32 ∧ Copied X' X.size F a 32 ∧ ∀ b n, b + n ≤ X.size → Copied X' b X b n := by
  intro X'
  have s1 := add_size X (baReadU64LE F a)
  have s2 := add_size (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))
  have s3 := add_size (add (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))) (baReadU64LE F (a + 16))
  have s4 := add_size (add (add (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))) (baReadU64LE F (a + 16))) (baReadU64LE F (a + 24))
  have k1 := add_new X F a (by omega)
  have k2 := add_new (add X (baReadU64LE F a)) F (a + 8) (by omega)
  have k3 := add_new (add (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))) F (a + 16) (by omega)
  have k4 := add_new (add (add (add X (baReadU64LE F a)) (baReadU64LE F (a + 8))) (baReadU64LE F (a + 16))) F (a + 24) (by omega)
  rw [s1] at k2; rw [s2, s1] at k3; rw [s3, s2, s1] at k4
  refine ⟨by show X'.size = _; rw [s4, s3, s2, s1], ?_, fun b n hb => ?_⟩
  · have j2 := ((add_kept _ (baReadU64LE F (a + 8)) X.size 8 (by omega)).trans k1).join k2
    have j3 := ((add_kept _ (baReadU64LE F (a + 16)) X.size 16 (by omega)).trans j2).join k3
    exact ((add_kept _ (baReadU64LE F (a + 24)) X.size 24 (by omega)).trans j3).join k4
  · exact (((add_kept _ _ b n (by omega)).trans (add_kept _ _ b n (by omega))).trans (add_kept _ _ b n (by omega))).trans (add_kept _ _ b n hb)

theorem leave_words (X F : ByteArray) (c o l k : UInt64) : let X' := add (add (add (add X c) o) l) k
    X'.size = X.size + 32 ∧ baReadU64LE X' X.size = c ∧ baReadU64LE X' (X.size + 8) = o ∧ baReadU64LE X' (X.size + 16) = l ∧ baReadU64LE X' (X.size + 24) = k ∧
      ∀ b n, b + n ≤ X.size → Copied X' b X b n := by
  intro X'
  have s1 := add_size X c
  have s2 := add_size (add X c) o
  have s3 := add_size (add (add X c) o) l
  have s4 := add_size (add (add (add X c) o) l) k
  show (add (add (add (add X c) o) l) k).size = _ ∧ _
  refine ⟨by rw [s4, s3, s2, s1], ?_, ?_, ?_, ?_, fun b n hb => ?_⟩
  · rw [((((add_kept _ k X.size 8 (by omega)).trans (add_kept _ l X.size 8 (by omega))).trans (add_kept _ o X.size 8 (by omega)))).r64 (by omega) (by omega)]; exact add_read X c
  · rw [((add_kept _ k (X.size + 8) 8 (by omega)).trans (add_kept _ l (X.size + 8) 8 (by omega))).r64 (by omega) (by omega), ← s1]; exact add_read (add X c) o
  · rw [(add_kept _ k (X.size + 16) 8 (by omega)).r64 (by omega) (by omega), show X.size + 16 = (add (add X c) o).size by omega]; exact add_read (add (add X c) o) l
  · rw [show X.size + 24 = (add (add (add X c) o) l).size by omega]; exact add_read _ k
  · exact (((add_kept _ _ b n (by omega)).trans (add_kept _ _ b n (by omega))).trans (add_kept _ _ b n (by omega))).trans (add_kept _ _ b n hb)

theorem add6 (X F : ByteArray) (h : 80 ≤ F.size) :
    let X' := add (add (add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56)) (r64 F 64)) (r64 F 72)
    X'.size = X.size + 48 ∧ Copied X' X.size F 32 48 ∧ ∀ b n, b + n ≤ X.size → Copied X' b X b n := by
  obtain ⟨a1, a2, a3⟩ := add4 X F 32 (by omega)
  show (add (add (add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56)) (r64 F 64)) (r64 F 72)).size = _ ∧ Copied (add (add (add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56)) (r64 F 64)) (r64 F 72)) _ _ _ _ ∧
    ∀ b n, b + n ≤ X.size → Copied (add (add (add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56)) (r64 F 64)) (r64 F 72)) b X b n
  have e : add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56) = add (add (add (add X (baReadU64LE F 32)) (baReadU64LE F (32 + 8))) (baReadU64LE F (32 + 16))) (baReadU64LE F (32 + 24)) := rfl
  rw [e]
  generalize add (add (add (add X (baReadU64LE F 32)) (baReadU64LE F (32 + 8))) (baReadU64LE F (32 + 16))) (baReadU64LE F (32 + 24)) = Y at a1 a2 a3
  have b1 := add_size Y (r64 F 64)
  have b2 := add_size (add Y (r64 F 64)) (r64 F 72)
  have n1 : Copied (add Y (r64 F 64)) Y.size F 64 8 := add_new Y F 64 (by omega)
  have n2 : Copied (add (add Y (r64 F 64)) (r64 F 72)) (add Y (r64 F 64)).size F 72 8 := add_new (add Y (r64 F 64)) F 72 (by omega)
  rw [a1] at n1; rw [b1, a1] at n2
  refine ⟨by rw [b2, b1, a1], ?_, fun b n hb => ?_⟩
  · have j1 := ((add_kept Y (r64 F 64) X.size 32 (by omega)).trans a2).join n1
    exact ((add_kept _ (r64 F 72) X.size 40 (by omega)).trans j1).join n2
  · exact ((add_kept _ _ b n (by omega)).trans (add_kept _ _ b n (by omega))).trans (a3 b n hb)

theorem add_if {X Y F : ByteArray} (z : UInt64) {a n : Nat} (h : Y.size = X.size + n ∧ Copied Y X.size F a n ∧ ∀ b m, b + m ≤ X.size → Copied Y b X b m) :
    ∃ Z, (if z == 0 then X else Y) = Z ∧ Z.size = X.size + (if z = 0 then 0 else n) ∧ (z ≠ 0 → Copied Z X.size F a n) ∧ ∀ b m, b + m ≤ X.size → Copied Z b X b m := by
  by_cases h0 : z = 0
  · refine ⟨X, ite_eq_left (by simp [h0]), by rw [ite_eq_left h0]; rfl, fun h => absurd h0 h, fun b n _ j _ => rfl⟩
  · refine ⟨Y, ite_eq_right (by simpa using h0), by rw [ite_eq_right h0]; exact h.1, fun _ => h.2.1, h.2.2⟩

theorem leave_ok (X F : ByteArray) (c o l k : UInt64) (hF : WfF c o l k F) (hX : X.size + 256 < 2 ^ 32) :
    let X' := leave X F c o l k
    X'.size ≤ X.size + 144 ∧ X.size ≤ X'.size ∧ (∀ b n, b + n ≤ X.size → Copied X' b X b n) ∧ WfX X' X.size.toUInt32 ∧ ∀ cfg vm, InF cfg c o l k F vm → InX cfg X' X.size.toUInt32 vm := by
  intro X'
  have hsz := hF.size
  have hp : X.size.toUInt32.toNat = X.size := by show X.size % 2 ^ 32 = _; omega
  obtain ⟨z1, w0, w1, w2, w3, k1⟩ := leave_words X F c o l k
  have e4 : X' = X' := rfl
  conv at e4 => rhs; dsimp only [X', leave]
  generalize add (add (add (add X c) o) l) k = X1 at z1 w0 w1 w2 w3 k1 e4
  obtain ⟨X2, q2, s2, r2, k2⟩ := add_if o (add6 X1 F (by omega))
  rw [q2] at e4
  obtain ⟨X3, q3, s3, r3, k3⟩ := add_if l (add4 X2 F 80 (by omega))
  rw [show (if l == 0 then X2 else add (add (add (add X2 (r64 F 80)) (r64 F 88)) (r64 F 96)) (r64 F 104)) = X3 from q3] at e4
  obtain ⟨X4, q4, s4, r4, k4⟩ := add_if k (add4 X3 F 112 (by omega))
  have q4 := e4.trans q4
  clear e4 q2 q3
  clear_value X'
  subst q4
  have le2 : X1.size ≤ X2.size := by rw [s2]; omega
  have le3 : X2.size ≤ X3.size := by rw [s3]; omega
  have le4 : X3.size ≤ X'.size := by rw [s4]; omega
  have keep : ∀ b n, b + n ≤ X1.size → Copied X' b X1 b n := fun b n hb => ((k4 b n (by omega)).trans (k3 b n (by omega))).trans (k2 b n hb)
  have wd : ∀ j, j + 8 ≤ 32 → baReadU64LE X' (X.size + j) = baReadU64LE X1 (X.size + j) := fun j hj => (keep _ 8 (by omega)).r64 (by omega) (by omega)
  have e0 : r64 X' X.size.toUInt32 = c := by unfold r64; rw [hp]; exact (wd 0 (by omega)).trans w0
  have e1 : r64 X' (X.size.toUInt32 + 8) = o := by rw [r64_at _ (by rw [hp]; show _ + 8 < _; omega), hp]; exact (wd 8 (by omega)).trans w1
  have e2 : r64 X' (X.size.toUInt32 + 16) = l := by rw [r64_at _ (by rw [hp]; show _ + 16 < _; omega), hp]; exact (wd 16 (by omega)).trans w2
  have e3 : r64 X' (X.size.toUInt32 + 24) = k := by rw [r64_at _ (by rw [hp]; show _ + 24 < _; omega), hp]; exact (wd 24 (by omega)).trans w3
  have pl : (rowL X.size.toUInt32 o).toNat = X2.size := by
    rw [rowL_nat (by rw [hp]; omega), hp, s2, z1]; split <;> omega
  have small : X'.size ≤ X.size + 144 := by rw [s4, s3, s2, z1]; split <;> split <;> split <;> omega
  have pk : (rowK (rowL X.size.toUInt32 o) l).toNat = X3.size := by
    rw [rowK_nat (by rw [pl]; omega), pl, s3]; split <;> omega
  have dD : o ≠ 0 → ∀ r < 11, rowD X' (X.size.toUInt32 + 32) r = rowD F 32 r := fun h0 r hr => by
    have a : (X.size.toUInt32 + 32).toNat = X1.size := by rw [at_add (by rw [hp]; show _ + 32 < _; omega), hp, z1]; rfl
    have hs : X2.size = X1.size + 48 := by rw [s2, ite_eq_right h0]
    refine rowD_copied ?_ (by rw [a]; omega) (by show 32 + 44 ≤ _; omega) (by rw [a]; omega) (by decide) hr
    rw [a]
    exact ((k4 _ 44 (by omega)).trans (k3 _ 44 (by omega))).trans ((r2 h0).part 0 44 (by omega))
  have dL : l ≠ 0 → ∀ i < 16, rowX X' (rowL X.size.toUInt32 o) i = rowX F 80 i := fun h0 r hr => by
    have hs : X3.size = X2.size + 32 := by rw [s3, ite_eq_right h0]
    refine rowX_copied ?_ (by rw [pl]; omega) (by show 80 + 32 ≤ _; omega) (by rw [pl]; omega) (by decide) hr
    rw [pl]
    exact (k4 _ 32 (by omega)).trans (r3 h0)
  have dK : k ≠ 0 → ∀ i < 16, rowX X' (rowK (rowL X.size.toUInt32 o) l) i = rowX F 112 i := fun h0 r hr => by
    have hs : X'.size = X3.size + 32 := by rw [s4, ite_eq_right h0]
    refine rowX_copied ?_ (by rw [pk]; omega) (by show 112 + 32 ≤ _; omega) (by rw [pk]; omega) (by decide) hr
    rw [pk]; exact r4 h0
  refine ⟨small, by omega, fun b n hb => (keep b n (by omega)).trans (k1 b n hb), ⟨by rw [hp]; exact hX, by rw [hp]; omega, ?_, ?_, ?_, ?_⟩, fun cfg vm h => ?_⟩
  · rw [e1, hp]; intro h0; rw [ite_eq_right h0] at s2; omega
  · rw [e1, e2, pl]; intro h0; rw [ite_eq_right h0] at s3; omega
  · rw [e1, e2, e3, pk]; intro h0; rw [ite_eq_right h0] at s4; omega
  · unfold xL xK; rw [e0, e1, e2, e3]
    exact hF.shape.rows (fun i hi h0 => dL (ne_zero_of_nib h0) i hi) (fun i hi h0 => dK (ne_zero_of_nib h0) i hi)
  · unfold InX xL xK xD; rw [e0, e1, e2, e3]
    exact Known.rows h hF.shape.o (fun i hi h0 => dD (ne_zero_of_nib h0) i hi) (fun i hi h0 => dL (ne_zero_of_nib h0) i hi) (fun i hi h0 => dK (ne_zero_of_nib h0) i hi)

/-- A record stays when bytes are appended behind it. -/
theorem WfX.kept {X X' : ByteArray} {p : UInt32} (h : WfX X p) (hs : X.size ≤ X'.size) (hk : ∀ b n, b + n ≤ X.size → Copied X' b X b n) :
    WfX X' p ∧ ∀ cfg vm, InX cfg X p vm ↔ InX cfg X' p vm := by
  have hl := h.lt; have hz := h.size
  have wd : ∀ k : UInt32, k.toNat + 8 ≤ 32 → r64 X' (p + k) = r64 X (p + k) := fun k hj => by
    rw [r64_at _ (by omega), r64_at _ (by omega)]; exact (hk _ 8 (by omega)).r64 (by omega) (by omega)
  have e0 : r64 X' p = r64 X p := by unfold r64; exact (hk _ 8 (by omega)).r64 (by omega) (by omega)
  have e1 := wd 8 (by decide); have e2 := wd 16 (by decide); have e3 := wd 24 (by decide)
  have dD : r64 X (p + 8) ≠ 0 → ∀ r < 11, rowD X' (p + 32) r = rowD X (p + 32) r := fun h0 r hr => by
    have a : (p + 32).toNat = p.toNat + 32 := at_add (by show _ + 32 < _; omega)
    have := h.o h0
    exact rowD_copied (hk _ _ (by omega)) (by omega) (by omega) (by omega) (by omega) hr
  have hL := rowL_nat hl (r64 X (p + 8))
  have hL' : (rowL p (r64 X (p + 8))).toNat ≤ p.toNat + 80 := by rw [hL]; split <;> omega
  have hK := rowK_nat (q := rowL p (r64 X (p + 8))) (by omega) (r64 X (p + 16))
  have hK' : (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16))).toNat ≤ p.toNat + 112 := by rw [hK]; split <;> omega
  have dL : r64 X (p + 16) ≠ 0 → ∀ i < 16, xL X' p i = xL X p i := fun h0 i hi => by
    have := h.l h0
    unfold xL; rw [e1]
    have hx := h.lt
    by_cases hb : (rowL p (r64 X (p + 8))).toNat + 64 < 2 ^ 32
    · exact rowX_copied (hk _ _ (by omega)) (by omega) (by omega) hb hb hi
    · omega
  have dK : r64 X (p + 24) ≠ 0 → ∀ i < 16, xK X' p i = xK X p i := fun h0 i hi => by
    have := h.k h0
    unfold xK; rw [e1, e2]
    by_cases hb : (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16))).toNat + 64 < 2 ^ 32
    · exact rowX_copied (hk _ _ (by omega)) (by omega) (by omega) hb hb hi
    · have a : r16 X' = r16 X' := rfl
      have := lt16 hi
      unfold rowX r16
      have hb2 : (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16)) + HShiftLeft.hShiftLeft i (1 : UInt32)).toNat = (rowK (rowL p (r64 X (p + 8))) (r64 X (p + 16))).toNat + 2 * i.toNat := by
        rw [at_add (by rw [shl1_nat hi]; omega), shl1_nat hi]
      rw [hb2]; exact (hk _ 2 (by omega)).r16 (by omega) (by omega)
  refine ⟨⟨hl, by omega, by rw [e1]; exact fun h0 => Nat.le_trans (h.o h0) hs, by rw [e1, e2]; exact fun h0 => Nat.le_trans (h.l h0) hs, by rw [e1, e2, e3]; exact fun h0 => Nat.le_trans (h.k h0) hs, ?_⟩,
    fun cfg vm => ?_⟩
  · rw [e0, e1, e2, e3]
    exact h.shape.rows (fun i hi h0 => dL (ne_zero_of_nib h0) i hi) (fun i hi h0 => dK (ne_zero_of_nib h0) i hi)
  · unfold InX; rw [e0, e1, e2, e3]
    constructor <;> intro h1
    · exact h1.rows h.shape.o (fun i hi h0 => dD (ne_zero_of_nib h0) i hi) (fun i hi h0 => dL (ne_zero_of_nib h0) i hi) (fun i hi h0 => dK (ne_zero_of_nib h0) i hi)
    · exact h1.rows h.shape.o (fun i hi h0 => (dD (ne_zero_of_nib h0) i hi).symm) (fun i hi h0 => (dL (ne_zero_of_nib h0) i hi).symm) (fun i hi h0 => (dK (ne_zero_of_nib h0) i hi).symm)

end Trjitt.Ir.FlatOptimizer.Fwd
