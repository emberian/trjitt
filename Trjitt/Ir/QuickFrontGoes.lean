import Trjitt.Ir.QuickFrontSlots
import Trjitt.Ir.QuickFrontTable

/-! # `goesOn` is main's question, asked later -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

/-- Whether a load at a leader goes on with a group of comparisons, by the slots around it: the leader's own tag `tp`, base `b` and destination `d2`; the branch `tb` in front of it;
the load `tl`, `a`, `d1` in front of that; and so on. `out3`: three slots back or on there is none. -/
def go (tp tb tl a b : UInt8) (l2 : Bool) (d1 d2 tn : UInt8) (out3 l3 : Bool) (tf tn2 c d d0 d3 : UInt8) : Bool :=
  if tp != 7 then false else
  if tb < 11 || tb > 14 || tl != 7 then false else
  if a ≥ 10 || b ≥ 10 then false else
  if l2 then a == b && d1 != a && d2 != a && ce tn else
  if out3 || !l3 || tf != 7 || tn != 7 || !ce tn2 then false else
  if c ≥ 10 || c == a || !((c == b && a == d) || (a == b && c == d)) then false else
  d0 != a && d0 != c && d1 != a && d1 != c && d2 != a && d2 != c && d3 != a && d3 != c

theorem byte_lo {s : ByteArray} {n q : Nat} (hs : s.size = 16 * n) (hq : q < n) {x : UInt32} :
    (x.toNat = 16 * q → byteAt s x = IrOpView.byte0 (loW s q)) ∧ (x.toNat = 16 * q + 2 → byteAt s x = IrOpView.byte2 (loW s q)) ∧ (x.toNat = 16 * q + 3 → byteAt s x = IrOpView.byte3 (loW s q)) := by
  obtain ⟨b0, _, b2, b3, _, _⟩ := loW_bytes s q (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [byteAt_eq, h, ite_eq_left (by omega)] <;> assumption

theorem sub_nat {i : UInt32} {k : Nat} (hk : k < 256) (h : k ≤ i.toNat) : (i - k.toUInt32).toNat = i.toNat - k := by
  have e : k.toUInt32.toNat = k := toUInt32_toNat (by omega)
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [e]; exact h)), e]
theorem add_nat {i : UInt32} {k : Nat} (hk : k < 256) (h : i.toNat + k < 2 ^ 32) : (i + k.toUInt32).toNat = i.toNat + k := by
  have e : k.toUInt32.toNat = k := toUInt32_toNat (by omega)
  rw [u32_add_toNat (by rw [e]; exact h), e]

/-- Main's question by the words of its slab. -/
theorem main_go {L : BitSet} {s : ByteArray} {n : Nat} (hs : s.size = 16 * n) (hn : n < 2 ^ 25) {pc : UInt32} (hpc : pc.toNat < n) :
    quickLoadContinuation L s pc = if pc.toNat < 2 ∨ n < pc.toNat + 2 then false else
      go (IrOpView.byte0 (loW s pc.toNat)) (IrOpView.byte0 (loW s (pc.toNat - 1))) (IrOpView.byte0 (loW s (pc.toNat - 2))) (IrOpView.byte3 (loW s (pc.toNat - 2)))
        (IrOpView.byte3 (loW s pc.toNat)) (L.test (pc.toNat - 2)) (IrOpView.byte2 (loW s (pc.toNat - 2))) (IrOpView.byte2 (loW s pc.toNat)) (IrOpView.byte0 (loW s (pc.toNat + 1)))
        (decide (pc.toNat < 3 ∨ n < pc.toNat + 3)) (L.test (pc.toNat - 3)) (IrOpView.byte0 (loW s (pc.toNat - 3))) (IrOpView.byte0 (loW s (pc.toNat + 2)))
        (IrOpView.byte3 (loW s (pc.toNat - 3))) (IrOpView.byte3 (loW s (pc.toNat + 1))) (IrOpView.byte2 (loW s (pc.toNat - 3))) (IrOpView.byte2 (loW s (pc.toNat + 1))) := by
  have hi : (pc <<< 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
  have lt2 : (decide (pc < 2)) = decide (pc.toNat < 2) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have lt3 : (decide (pc < 3)) = decide (pc.toNat < 3) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have a32 : (pc <<< 4 + 32).toNat = 16 * pc.toNat + 32 := by have := add_nat (i := pc <<< 4) (k := 32) (by decide) (by omega); rw [hi] at this; exact this
  have a48 : (pc <<< 4 + 48).toNat = 16 * pc.toNat + 48 := by have := add_nat (i := pc <<< 4) (k := 48) (by decide) (by omega); rw [hi] at this; exact this
  show (let i := pc <<< 4
    if pc < 2 || (i + 32).toNat > s.size || byteAt s i != 7 then false else
    let branch := byteAt s (i - 16)
    let last := i - 32
    if branch < 11 || branch > 14 || byteAt s last != 7 then false else
    let a := byteAt s (last + 3)
    let b := byteAt s (i + 3)
    if a ≥ 10 || b ≥ 10 then false else
    if testU32 L (pc - 2) then a == b && byteAt s (last + 2) != a && byteAt s (i + 2) != a && ce (byteAt s (i + 16))
    else
      let first := i - 48
      if pc < 3 || (i + 48).toNat > s.size || !testU32 L (pc - 3) || byteAt s first != 7 || byteAt s (i + 16) != 7 || !ce (byteAt s (i + 32)) then false else
      let c := byteAt s (first + 3)
      let d := byteAt s (i + 19)
      if c ≥ 10 || c == a || !((c == b && a == d) || (a == b && c == d)) then false else
      let d0 := byteAt s (first + 2)
      let d1 := byteAt s (last + 2)
      let d2 := byteAt s (i + 2)
      let d3 := byteAt s (i + 18)
      d0 != a && d0 != c && d1 != a && d1 != c && d2 != a && d2 != c && d3 != a && d3 != c) = _
  dsimp only
  rw [lt2, lt3, a32, a48, hs]
  by_cases h0 : pc.toNat < 2 ∨ n < pc.toNat + 2
  · rw [ite_eq_left h0, ite_eq_left]
    rcases h0 with h | h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega : 16 * pc.toNat + 32 > 16 * n)]; simp
  rw [ite_eq_right h0, decide_eq_false (by omega : ¬ pc.toNat < 2), decide_eq_false (by omega : ¬ 16 * pc.toNat + 32 > 16 * n)]
  have s16 := sub_nat (i := pc <<< 4) (k := 16) (by decide) (by omega)
  have s32 := sub_nat (i := pc <<< 4) (k := 32) (by decide) (by omega)
  have t2 := sub_nat (i := pc) (k := 2) (by decide) (by omega)
  have a2 := add_nat (i := pc <<< 4) (k := 2) (by decide) (by omega)
  have a3 := add_nat (i := pc <<< 4) (k := 3) (by decide) (by omega)
  have a16 := add_nat (i := pc <<< 4) (k := 16) (by decide) (by omega)
  have a18 := add_nat (i := pc <<< 4) (k := 18) (by decide) (by omega)
  have a19 := add_nat (i := pc <<< 4) (k := 19) (by decide) (by omega)
  rw [hi] at s16 s32 a2 a3 a16 a18 a19
  have l2 := add_nat (i := pc <<< 4 - 32) (k := 2) (by decide) (by rw [show (pc <<< 4 - 32).toNat = _ from s32]; omega)
  have l3 := add_nat (i := pc <<< 4 - 32) (k := 3) (by decide) (by rw [show (pc <<< 4 - 32).toNat = _ from s32]; omega)
  rw [show (pc <<< 4 - 32).toNat = _ from s32] at l2 l3
  have b0 : byteAt s (pc <<< 4) = _ := (byte_lo hs hpc).1 hi
  have b1 : byteAt s (pc <<< 4 - 16) = _ := (byte_lo hs (q := pc.toNat - 1) (by omega)).1 (by rw [show (pc <<< 4 - 16).toNat = _ from s16]; omega)
  have b2 : byteAt s (pc <<< 4 - 32) = _ := (byte_lo hs (q := pc.toNat - 2) (by omega)).1 (by rw [show (pc <<< 4 - 32).toNat = _ from s32]; omega)
  have b3 : byteAt s (pc <<< 4 - 32 + 3) = _ := (byte_lo hs (q := pc.toNat - 2) (by omega)).2.2 (by rw [show (pc <<< 4 - 32 + 3).toNat = _ from l3]; omega)
  have b4 : byteAt s (pc <<< 4 - 32 + 2) = _ := (byte_lo hs (q := pc.toNat - 2) (by omega)).2.1 (by rw [show (pc <<< 4 - 32 + 2).toNat = _ from l2]; omega)
  have b5 : byteAt s (pc <<< 4 + 3) = _ := (byte_lo hs hpc).2.2 a3
  have b6 : byteAt s (pc <<< 4 + 2) = _ := (byte_lo hs hpc).2.1 a2
  have b7 : byteAt s (pc <<< 4 + 16) = _ := (byte_lo hs (q := pc.toNat + 1) (by omega)).1 (by rw [show (pc <<< 4 + 16).toNat = _ from a16]; omega)
  have b8 : byteAt s (pc <<< 4 + 18) = _ := (byte_lo hs (q := pc.toNat + 1) (by omega)).2.1 (by rw [show (pc <<< 4 + 18).toNat = _ from a18]; omega)
  have b9 : byteAt s (pc <<< 4 + 19) = _ := (byte_lo hs (q := pc.toNat + 1) (by omega)).2.2 (by rw [show (pc <<< 4 + 19).toNat = _ from a19]; omega)
  rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, testU32_eq, show (pc - 2).toNat = _ from t2]
  unfold go
  by_cases h3 : pc.toNat < 3 ∨ n < pc.toNat + 3
  · have e : (decide (pc.toNat < 3) || decide (16 * pc.toNat + 48 > 16 * n)) = true := by
      rcases h3 with h | h
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_true (by omega : 16 * pc.toNat + 48 > 16 * n)]; simp
    rw [e, decide_eq_true h3]
    simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.or_assoc]
  · have s48 := sub_nat (i := pc <<< 4) (k := 48) (by decide) (by omega)
    have t3 := sub_nat (i := pc) (k := 3) (by decide) (by omega)
    rw [hi] at s48
    have f2 := add_nat (i := pc <<< 4 - 48) (k := 2) (by decide) (by rw [show (pc <<< 4 - 48).toNat = _ from s48]; omega)
    have f3 := add_nat (i := pc <<< 4 - 48) (k := 3) (by decide) (by rw [show (pc <<< 4 - 48).toNat = _ from s48]; omega)
    rw [show (pc <<< 4 - 48).toNat = _ from s48] at f2 f3
    have c0 : byteAt s (pc <<< 4 - 48) = _ := (byte_lo hs (q := pc.toNat - 3) (by omega)).1 (by rw [show (pc <<< 4 - 48).toNat = _ from s48]; omega)
    have c1 : byteAt s (pc <<< 4 - 48 + 3) = _ := (byte_lo hs (q := pc.toNat - 3) (by omega)).2.2 (by rw [show (pc <<< 4 - 48 + 3).toNat = _ from f3]; omega)
    have c2 : byteAt s (pc <<< 4 - 48 + 2) = _ := (byte_lo hs (q := pc.toNat - 3) (by omega)).2.1 (by rw [show (pc <<< 4 - 48 + 2).toNat = _ from f2]; omega)
    have c3 : byteAt s (pc <<< 4 + 32) = _ := (byte_lo hs (q := pc.toNat + 2) (by omega)).1 (by rw [a32]; omega)
    rw [decide_eq_false h3, decide_eq_false (by omega : ¬ pc.toNat < 3), decide_eq_false (by omega : ¬ 16 * pc.toNat + 48 > 16 * n), testU32_eq, show (pc - 3).toNat = _ from t3, c0, c1, c2, c3]
    simp only [Bool.false_or]

/-- Only the loads in front with a base below ten matter. -/
theorem go_last {tp tb tl a b : UInt8} {l2 : Bool} {d1 d2 tn : UInt8} {o3 l3 : Bool} {tf tn2 c d d0 d3 : UInt8} (h : ¬ (tl = 7 ∧ a < 10)) :
    go tp tb tl a b l2 d1 d2 tn o3 l3 tf tn2 c d d0 d3 = false := by
  unfold go
  by_cases h1 : tl = 7
  · have : a ≥ 10 := UInt8.not_lt.mp fun h2 => h ⟨h1, h2⟩
    rw [decide_eq_true this]; simp
  · rw [show (tl != 7) = true from bne_iff_ne.mpr h1]; simp

theorem go_first {tp tb tl a b : UInt8} {l2 : Bool} {d1 d2 tn : UInt8} {o3 l3 : Bool} {tf tn2 c d d0 d3 : UInt8} (h : ¬ (tf = 7 ∧ c < 10)) :
    go tp tb tl a b l2 d1 d2 tn o3 l3 tf tn2 c d d0 d3 = go tp tb tl a b l2 d1 d2 tn true l3 tf tn2 c d d0 d3 := by
  unfold go
  by_cases h1 : tf = 7
  · have : c ≥ 10 := UInt8.not_lt.mp fun h2 => h ⟨h1, h2⟩
    simp only [decide_eq_true this, Bool.true_or, ↓reduceIte, ite_self]
  · simp only [show (tf != 7) = true from bne_iff_ne.mpr h1, Bool.true_or, Bool.or_true, ↓reduceIte]

/-- With no third slot what lies there does not matter. -/
theorem go_out {tp tb tl a b : UInt8} {l2 : Bool} {d1 d2 tn : UInt8} {l3 l3' : Bool} {tf tn2 c d d0 d3 tf' tn2' c' d' d0' d3' : UInt8} :
    go tp tb tl a b l2 d1 d2 tn true l3 tf tn2 c d d0 d3 = go tp tb tl a b l2 d1 d2 tn true l3' tf' tn2' c' d' d0' d3' := by
  unfold go
  simp only [Bool.true_or, ↓reduceIte]

theorem go_branch {tp tb tb' tl a b : UInt8} {l2 : Bool} {d1 d2 tn : UInt8} {o3 l3 : Bool} {tf tn2 c d d0 d3 : UInt8} (h : (tb < 11 || tb > 14) = (tb' < 11 || tb' > 14)) :
    go tp tb tl a b l2 d1 d2 tn o3 l3 tf tn2 c d d0 d3 = go tp tb' tl a b l2 d1 d2 tn o3 l3 tf tn2 c d d0 d3 := by
  unfold go; rw [h]

end Trjitt.Ir.QuickFront.Fuse
