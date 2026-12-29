-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatTiles
import Trjitt.Ir.FlatPreds
import Trjitt.Ir.FlatLists
import Trjitt.Ir.FlatSlots

/-!
# The edges between the blocks

One round of `edges` takes the last operation of a block and enters where control goes from it. `Edged k`: what holds after the blocks below `k`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- What `edges` may take for granted: `v` marks where blocks start, `B0` is their table. -/
structure Given (p : PackedIrProg) (v num raw B0 : ByteArray) (nb : UInt32) : Prop where
  pl     : Plain 19 p
  tiled  : Tiled v p.numSlots.toUInt32 num B0 nb.toNat
  leaves : ∀ q, q + 1 < p.numSlots → (p.getSlot q).isBlockTerminator = true ∨ Returns p q → tst v (q + 1) = true
  jumps  : ∀ q < p.numSlots, ∀ t < p.numSlots, (p.getSlot q).isBlockTerminator = true → HasFlowEdge p q t → tst v t = true
  callee : ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → tst v c.toNat = true
  raw    : raw = p.rawText ∨ (raw = .empty ∧ ∀ q < p.numSlots, Returns p q → (p.getSlot q).isCall = true)

/-- Control goes from block `c` to block `a`. -/
def Flow (p : PackedIrProg) (B : ByteArray) (c a : Nat) : Prop := ∃ q, first B c ≤ q ∧ EndsAt p B c q ∧ HasFlowEdge p q (first B a)
/-- Block `c` calls block `a`, or a call at the end of `c` comes back to `a`. -/
def Barr (p : PackedIrProg) (B : ByteArray) (c a : Nat) : Prop :=
  (first B a = stop B c ∧ Returns p (stop B c - 1)) ∨ ∃ k, p.getSlot (stop B c - 1) = .callImm k ∧ k.toNat = first B a
/-- What the lists say. -/
def Goes (p : PackedIrProg) (B : ByteArray) (c a : Nat) : Prop :=
  ((p.getSlot (stop B c - 1)).isBlockTerminator = true ∧ HasFlowEdge p (stop B c - 1) (first B a) ∧ first B a ≠ stop B c) ∨ ∃ k, p.getSlot (stop B c - 1) = .callImm k ∧ k.toNat = first B a
/-- The last word of a block without its degree. -/
def capOf (p : PackedIrProg) (lead B : ByteArray) (c : Nat) : UInt32 :=
  (ShiftLeft.shiftLeft (tagOf (p.getSlotRaw (stop B c - 1)).1) (16 : UInt32)) ||| (if tst lead (first B c) then 4 else 0)

structure Edged (p : PackedIrProg) (lead B0 : ByteArray) (nb k : Nat) (B H : ByteArray) : Prop where
  preds : Preds B0 nb (fun a => if a < k then capOf p lead B0 a else 0) (fun c a => c < k ∧ Flow p B0 c a) (fun a => first B0 a = p.entryPc ∨ ∃ c < k, Barr p B0 c a) B
  lists : Lists nb (Goes p B0) k H
  whole : ∀ c < k, ∀ d v, p.getSlot (stop B0 c - 1) ≠ .lddw d v

/-! ## Words -/

theorem up_or {w T L : UInt32} (h0 : w &&& UP = 0) (h1 : T &&& 3 = 0) (h2 : L &&& 3 = 0) : (w ||| T ||| L) &&& UP = T ||| L := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h0
  have h1 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h1
  have h2 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h2
  have hu : ∀ i : Fin 32, UP.toBitVec.getLsbD i.val = !(3 : UInt32).toBitVec.getLsbD i.val := by decide
  have hu := hu ⟨i, hi⟩
  have z : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h0 h1 h2 ⊢
  rw [z] at h0 h1 h2; dsimp only at hu; rw [hu] at h0 ⊢
  revert h0 h1 h2; generalize w.toBitVec.getLsbD i = a; generalize T.toBitVec.getLsbD i = b; generalize L.toBitVec.getLsbD i = c; generalize (3 : UInt32).toBitVec.getLsbD i = d
  revert a b c d; decide
theorem shl16_low (x : UInt32) : (ShiftLeft.shiftLeft x (16 : UInt32)) &&& 3 = 0 := by
  apply UInt32.toNat_inj.mp; rw [low_nat]
  show (x <<< (16 : UInt32)).toNat % 4 = 0
  rw [UInt32.toNat_shiftLeft, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq]; omega
theorem four_low (c : Bool) : (if c then (4 : UInt32) else 0) &&& 3 = 0 := by cases c <;> decide

/-! ## Where control goes from the last operation -/

section
variable {p : PackedIrProg} {v num raw B0 : ByteArray} {nb : UInt32} (G : Given p v num raw B0 nb)
include G

theorem Given.tiles : Tiles p.numSlots B0 nb.toNat := by have h := G.tiled.toTiles; rwa [num_nat G.pl.toSized] at h
theorem Given.start {q : Nat} (hq : q < p.numSlots) (h : tst v q = true) : IsStart B0 nb.toNat q := G.tiled.mark q (by rw [num_nat G.pl.toSized]; exact hq) h
theorem Given.shape {q : Nat} (hq : q < p.numSlots) : Shape p q (tagOf (p.getSlotRaw q).1) := FlatOptimizer.shape (Nat.lt_trans hq G.pl.lt) (G.pl.at_ q hq)
theorem Given.tag19 {q : Nat} (hq : q < p.numSlots) (h : 19 < (tagOf (p.getSlotRaw q).1).toNat) : False := by
  have h1 := UInt32.le_iff_toNat_le.mp (G.pl.tags q hq); have : (19 : UInt32).toNat = 19 := rfl; omega

/-- A branch, a call or a return ends its block. -/
theorem Given.ends {c q : Nat} (hc : c < nb.toNat) (h1 : first B0 c ≤ q) (h2 : q < stop B0 c) (h : (p.getSlot q).isBlockTerminator = true ∨ Returns p q) : stop B0 c = q + 1 := by
  refine G.tiles.ends_at hc h1 h2 ?_
  have := G.tiles.stop_num hc
  by_cases e : q + 1 = p.numSlots
  · exact .inr e
  · exact .inl (G.start (by omega) (G.leaves q (by omega) h))

theorem Given.flow_out {c a : Nat} (hc : c < nb.toNat) (ha : a < nb.toNat) (f : Flow p B0 c a) :
    HasFlowEdge p (stop B0 c - 1) (first B0 a) ∨ (p.getSlot (stop B0 c - 1) = .empty ∧ first B0 a = stop B0 c) := by
  obtain ⟨q, h1, h2 | ⟨h2, h3⟩, h4⟩ := f
  · left; rw [← h2]; exact h4
  · right
    have hs := G.tiles.stop_num hc
    have no : ¬ ((p.getSlot q).isBlockTerminator = true) := fun h => by have := G.ends hc h1 (by omega) (.inl h); omega
    refine ⟨by rw [← h2]; exact h3, ?_⟩
    cases G.shape (q := q) (by omega) with
    | cond _ b => exact absurd b no
    | jump _ b => exact absurd b no
    | call _ _ o => exact absurd (by rw [o]; rfl) no
    | sys _ _ o => exact absurd (by rw [o]; rfl) no
    | reg _ _ o => exact absurd (by rw [o]; rfl) no
    | exit _ o => exact absurd (by rw [o]; rfl) no
    | wide _ d w o => unfold HasFlowEdge at h4; rw [o] at h4; exact h4.trans h2
    | step _ _ _ _ _ f => have h := (f _).mp h4; have := G.tiles.inside ha hc (by omega); omega
    | empty _ o => unfold HasFlowEdge at h4; rw [o] at h4; exact h4.elim
    | other h => exact (G.tag19 (by omega) h).elim

theorem Given.name (x : UInt32) {a : Nat} (ha : a < nb.toNat) (e : first B0 a = x.toNat) : a = (blockAt num p.numSlots.toUInt32 x).toNat := (G.tiled.name x a ha e).symm

theorem Given.returns {q : Nat} (hq : q < p.numSlots) (h : Returns p q) : (p.getSlot q).isCall = true ∨ textCall raw q.toUInt32 = true := by
  rcases G.raw with e | ⟨_, e⟩
  · refine h.imp_right fun h => ?_
    have := G.pl.lt; have hn := nat_u32 (n := q) (by omega)
    rw [e, textCall_eq p (by omega), hn]; exact h.2.2
  · exact .inl (e q hq h)
end

/-! ## One block -/

/-- What `edges` does with the last operation of block `b`: `T` the block a branch goes to, `C` the block a call goes to, `k` the rest of the walk. -/
def turn (b tag T C next : UInt32) (B H : ByteArray) (k : ByteArray → ByteArray → Edges) : Edges :=
  if tag - 11 < 4 then k (if T == next then edge (put B b 12 T) b T else edge (edge (put B b 12 T) b T) b next) (far H b T)
  else if tag == 10 then k (edge (put B b 8 T) b T) (far H b T)
  else if tag == 15 then k (barrier (barrier (put B b 16 C) C) next) (far H b C)
  else if tag == 16 || tag == 17 then k (barrier B next) H
  else if tag == 18 then k (put B b 8 none32) H
  else if tag == 6 then ⟨B, .empty⟩
  else k (edge B b next) H

section
variable {p : PackedIrProg} {v num raw lead B0 : ByteArray} {nb : UInt32} (G : Given p v num raw B0 nb)
include G

/-- What is left to say of block `b`. -/
theorem Given.done {b : UInt32} (hb : b.toNat < nb.toNat) {next : UInt32} (nxt : ∀ a < nb.toNat, first B0 a = stop B0 b.toNat → a = next.toNat)
    (old : ∀ c < b.toNat, ∀ d v, p.getSlot (stop B0 c - 1) ≠ .lddw d v)
    {E : Nat → Nat → Prop} {Q : Nat → Prop} {B' H' : ByteArray} (P' : Preds B0 nb.toNat (fun a => if a < b.toNat + 1 then capOf p lead B0 a else 0) E Q B') (L' : Lists nb.toNat (Goes p B0) (b.toNat + 1) H')
    (h1 : ∀ c a, c < b.toNat ∧ Flow p B0 c a → E c a) (h2 : ∀ a < nb.toNat, Flow p B0 b.toNat a → E b.toNat a)
    (h3 : ∀ a, (first B0 a = p.entryPc ∨ ∃ c < b.toNat, Barr p B0 c a) ∨ (textCall raw (stop B0 b.toNat - 1).toUInt32 = true ∧ a = next.toNat) → Q a)
    (h4 : (p.getSlot (stop B0 b.toNat - 1)).isCall = true → ∀ a < nb.toNat, Barr p B0 b.toNat a → Q a)
    (h5 : ∀ d w, p.getSlot (stop B0 b.toNat - 1) ≠ .lddw d w) : Edged p lead B0 nb.toNat (b.toNat + 1) B' H' := by
  have ret := G.returns (q := stop B0 b.toNat - 1) (by have := G.tiles.lt _ hb; have := G.tiles.stop_num hb; omega)
  refine ⟨P'.mono (fun _ _ => rfl) (fun c a ha k => ?_) (fun a ha q => ?_), L', fun c hc => ?_⟩
  · by_cases e : c = b.toNat
    · rw [e]; exact h2 a ha (e ▸ k.2)
    · exact h1 c a ⟨by omega, k.2⟩
  · rcases q with q | ⟨c, hc, q⟩
    · exact h3 a (.inl (.inl q))
    · by_cases e : c = b.toNat
      · rw [e] at q
        by_cases hcall : (p.getSlot (stop B0 b.toNat - 1)).isCall = true
        · exact h4 hcall a ha q
        · rcases q with ⟨q1, q2⟩ | ⟨k, q1, _⟩
          · exact h3 a (.inr ⟨(ret q2).resolve_left hcall, nxt a ha q1⟩)
          · exact absurd (by rw [q1]; rfl) hcall
      · exact h3 a (.inl (.inr ⟨c, by omega, q⟩))
  · by_cases e : c = b.toNat
    · rw [e]; exact h5
    · exact old c (by omega)

end

end Trjitt.Ir.FlatOptimizer
