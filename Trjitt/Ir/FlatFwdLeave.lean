-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdWalk

/-!
# The end of a block, and the start of the next

`Next` is `forward` between two blocks. `block_end` closes the open block: windows, what it leaves, its flags. `block_start` opens another with what `entry` allows.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## Words of the table of blocks -/

theorem fld_nat {b k : UInt32} (hb : b.toNat < 2 ^ 26) (hk : k.toNat < 32) : ((b <<< 5) + k).toNat = 32 * b.toNat + k.toNat := by
  show (HShiftLeft.hShiftLeft b (5 : UInt32) + k).toNat = _
  have e : (HShiftLeft.hShiftLeft b (5 : UInt32)).toNat = 32 * b.toNat := by
    rw [UInt32.toNat_shiftLeft, show (5 : UInt32).toNat % 32 = 5 from rfl, Nat.shiftLeft_eq]; omega
  rw [at_add (by rw [e]; omega), e]
theorem fld_word (B : ByteArray) {b k : UInt32} (hb : b.toNat < 2 ^ 26) (hk : k.toNat < 32) : fld B b k = wordOf B b.toNat k.toNat := by unfold fld FlatOptimizer.r32 wordOf; rw [fld_nat hb hk]
theorem put_size (B : ByteArray) (b k v : UInt32) : (put B b k v).size = B.size := by unfold put w32; simp
theorem put_word (B : ByteArray) {b k v : UInt32} (hb : b.toNat < 2 ^ 26) (hk : k.toNat + 4 ≤ 32) (hs : 32 * b.toNat + 32 ≤ B.size) (a j : Nat) (hk4 : k.toNat % 4 = 0) (hj : j % 4 = 0) (hj2 : j + 4 ≤ 32) :
    wordOf (put B b k v) a j = if a = b.toNat ∧ j = k.toNat then v else wordOf B a j := by
  unfold put w32 wordOf
  rw [fld_nat hb (by omega)]
  split
  · rename_i h; rw [h.1, h.2]; exact baReadU32LE_write_self _ _ _ (by omega)
  · rename_i h; exact baReadU32LE_write_disjoint _ _ _ _ (by omega)

/-! ## Flags -/

theorem or_and_mask (x m n : UInt32) (h : m &&& n = 0) : (x ||| m) &&& n = x &&& n := ext32 fun i _ => by
  have := congrArg (fun v : UInt32 => v.toBitVec.getLsbD i) h
  simp only [and32] at this
  simp only [and32, or32, Bool.and_or_distrib_right, this]; simp
theorem and_or_self (x m n : UInt32) (h : m &&& n = n) : (x ||| m) &&& n = n := ext32 fun i _ => by
  have := congrArg (fun v : UInt32 => v.toBitVec.getLsbD i) h
  simp only [and32] at this
  simp only [and32, or32, Bool.and_or_distrib_right, this]; simp

/-! ## Between two blocks -/

/-- `forward` when a block is done. -/
def Next (C : Ctx) (i : UInt32) (s F X T B : ByteArray) : Walked :=
  if i < C.nb then
    let b := r32 C.order (i <<< 2)
    let w := fld B b 28
    if b < C.nb && w &&& 16 == 0 then
      let how := entry C B b w
      if how == 0 then forward C (i + 1) b (fld B b 0) (fld B b 4) 0 0 0 0 0 s F X T B
      else
        let p := recOf B (fld B b 20)
        let F := if how == 1 then carry F X p else join F X p (recOf B (fld B b 24))
        forward C (i + 1) b (fld B b 0) (fld B b 4) (r64 F 0) (r64 F 8) (r64 F 16) (r64 F 24) 0 s F X T B
    else forward C (i + 1) b 0 0 0 0 0 0 0 s F X T B
  else ⟨s, B⟩

theorem not_lt_self (e : UInt32) : ¬ e < e := fun h => Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp h)

/-- No block is open: `forward` goes on to the next. -/
theorem idle_next (C : Ctx) (i b live : UInt32) (s F X T B : ByteArray) (hT : seen T = 0) : forward C i b 0 0 0 0 0 0 live s F X T B = Next C i s F X T B := by
  have eq := forward.eq_1 C i b 0 0 0 0 0 0 live s F X T B
  rw [ite_eq_right (not_lt_self 0)] at eq
  have h0 : r32 T 4 = 0 := UInt32.toNat_inj.mp hT
  rw [h0] at eq
  exact eq

/-- The end of a block that has begun. -/
theorem end_next (C : Ctx) (i b e : UInt32) (c o l k : UInt64) (live : UInt32) (s F X T B : ByteArray) (he : e ≠ 0) :
    forward C i b e e c o l k live s F X T B =
      Next C i (if r32 T 4 == 0 then s else windows (if r32 T 4 == 0 then T else assign (r32 T 0) 0 none32 none32 T) (r32 T 4) 0 s) F (if (c ||| o ||| l ||| k) != 0 then leave X F c o l k else X)
        (if r32 T 4 == 0 then (if r32 T 4 == 0 then T else assign (r32 T 0) 0 none32 none32 T) else w64 (if r32 T 4 == 0 then T else assign (r32 T 0) 0 none32 none32 T) 0 0)
        (if (c ||| o ||| l ||| k) != 0 then put (put B b 16 X.size.toUInt32) b 28 (fld B b 28 ||| 48) else put B b 28 (fld B b 28 ||| 16)) := by
  have eq := forward.eq_1 C i b e e c o l k live s F X T B
  rw [ite_eq_right (not_lt_self e)] at eq
  rw [show (e == 0) = false by simpa using he] at eq
  exact eq

/-! ## Runs closed -/

theorem assign_size (nr : UInt32) : ∀ (m : Nat) (i r0 r1 : UInt32) (t : ByteArray), nr.toNat - i.toNat = m → (assign nr i r0 r1 t).size = t.size := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i r0 r1 t hm
    rw [assign]
    by_cases hi : i < nr
    · rw [ite_eq_left hi]
      have hlt := up_one hi
      dsimp only
      split
      · rw [ih _ (by omega) (i + 1) i r1 _ rfl]; unfold w32; simp
      · rw [ih _ (by omega) (i + 1) r0 i _ rfl]; unfold w32; simp
    · rw [ite_eq_right hi]

/-- The windows of a block: the recorded slots are lowered, the others stay, and the table is empty again. -/
theorem close_runs {T : ByteArray} {live : UInt32} {lo hi : Nat} (h : Runs T live lo hi) (hhi : hi ≤ 2 ^ 24) (s : ByteArray) (hs : 16 * hi ≤ s.size) :
    let T1 := if r32 T 4 == 0 then T else assign (r32 T 0) 0 none32 none32 T
    let s' := if r32 T 4 == 0 then s else windows T1 (r32 T 4) 0 s
    let T' := if r32 T 4 == 0 then T1 else w64 T1 0 0
    (∀ n, Runs T' 0 n n) ∧ seen T' = 0 ∧ s'.size = s.size ∧ (∀ q, (∀ j < seen T, slotAt T j ≠ q) → rawAt s' q = rawAt s q) ∧
      ∀ j < seen T, ∃ ws delta : UInt32, ws < 2 ∧ delta.toNat < 2 ^ 16 ∧ rawAt s' (slotAt T j) = (lowered (rawAt s (slotAt T j)).1 ws delta, (rawAt s (slotAt T j)).2) := by
  intro T1 s' T'
  by_cases h0 : (r32 T 4 == 0) = true
  · have z : seen T = 0 := by show (r32 T 4).toNat = 0; rw [eq_of_beq h0]; rfl
    have e1 : T1 = T := ite_eq_left h0
    have e2 : s' = s := ite_eq_left h0
    have e3 : T' = T := (ite_eq_left h0).trans e1
    rw [e2, e3]
    exact ⟨h.empty z, z, rfl, fun _ _ => rfl, fun j hj => by omega⟩
  · have e1 : T1 = assign (r32 T 0) 0 none32 none32 T := ite_eq_right h0
    have e2 : s' = windows T1 (r32 T 4) 0 s := ite_eq_right h0
    have e3 : T' = w64 T1 0 0 := ite_eq_right h0
    have hc := h.count; have hf := h.few
    have sz : T1.size = T.size := by rw [e1]; exact assign_size _ _ 0 none32 none32 T rfl
    obtain ⟨g1, g2⟩ := assign_ok (r32 T 0) (by show runs T < _; omega) _ 0 none32 none32 T rfl (fun j hj => absurd hj (Nat.not_lt_zero _))
    rw [← e1] at g1 g2
    have hT : T.size ≠ 0 := fun hz => h0 (by show (baReadU32LE T 4 == 0) = true; rw [Runs.zero hz]; rfl)
    obtain ⟨s1, s2⟩ := h.size.resolve_left hT
    have a1 : ∀ j < seen T, slotAt T1 j = slotAt T j := fun j hj => congrArg UInt32.toNat (g2 _ (.inr (by omega)) (by omega))
    have a2 : ∀ j < seen T, runAt T1 j = runAt T j := fun j hj => congrArg UInt32.toNat (g2 _ (.inr (by omega)) (by omega))
    obtain ⟨w1, w2, w3⟩ := windows_ok T1 (r32 T 4) (by show seen T < _; omega) (by rw [sz]; exact s2) (z := hi) hhi (fun j hj => by rw [a1 j hj]; exact (h.slot j hj).2)
      (fun j hj => by have := h.run j hj; rw [a2 j hj]; exact ⟨by omega, g1 _ (by show _ < max (runs T) _; omega)⟩)
      (fun i j hij hj => by rw [a1 j hj, a1 i (Nat.lt_trans hij hj)]; exact h.once i j hij hj) _ 0 s rfl hs
    have r := fun n => Runs.reset (T := T1) (by rw [sz]; exact .inr s1) n
    rw [e2, e3]
    refine ⟨r, ?_, w1, fun q hq => w2 q fun j _ hj => by rw [a1 j hj]; exact hq j hj, fun j hj => ?_⟩
    · have := (r 0).count; omega
    · have := w3 j (Nat.zero_le _) hj; rw [a1 j hj] at this; exact this

end Trjitt.Ir.FlatOptimizer.Fwd
