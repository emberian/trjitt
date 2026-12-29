-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatTurn

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

section
variable {p : PackedIrProg} {v num raw lead B0 : ByteArray} {nb : UInt32} (G : Given p v num raw B0 nb)
include G

/-- The words of block `b` but its predecessors, and its degree as it was. -/
theorem Edged.head {b : UInt32} (hb : b.toNat < nb.toNat) {B H : ByteArray} (st : Edged p lead B0 nb.toNat b.toNat B H) (next : UInt32) :
    Preds B0 nb.toNat (fun a => if a < b.toNat + 1 then capOf p lead B0 a else 0) (fun c a => c < b.toNat ∧ Flow p B0 c a) (fun a => first B0 a = p.entryPc ∨ ∃ c < b.toNat, Barr p B0 c a)
      (put (put (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) b 28
        (wordOf B b.toNat 28 ||| (ShiftLeft.shiftLeft (tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1) (16 : UInt32)) ||| (if tst lead (first B0 b.toNat) then 4 else 0))) := by
  have hnb : nb.toNat < 2 ^ 27 := Nat.lt_of_le_of_lt G.tiles.nb_le G.pl.lt
  have hs := G.tiled.size
  have P := st.preds
  have hsz := P.size
  have w := wordOf_w64 (b := b) (k := 8) B (next.toUInt64 ||| 0xFFFFFFFF00000000) (by omega) (by decide) rfl (by omega)
  have w28 : ∀ a k, k = 0 ∨ k = 4 ∨ k = 20 ∨ k = 24 ∨ k = 28 → wordOf (put (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) a k = wordOf B a k := fun a k hk => by
    have e8 : (8 : UInt32).toNat = 8 := rfl; have e16 : (16 : UInt32).toNat = 16 := rfl
    rw [wordOf_put_ne _ _ (by omega) (by decide) rfl a k (by omega) (by omega) (by omega), w a k (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have h0 : wordOf B b.toNat 28 &&& UP = 0 := by rw [P.high _ hb, ite_eq_right (Nat.lt_irrefl _)]
  have Q := (P.side (B' := put (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) (by rw [size_put, size_w64]) fun a _ k hk => w28 a k hk).head hnb hs hb
    (wordOf B b.toNat 28 ||| (ShiftLeft.shiftLeft (tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1) (16 : UInt32)) ||| (if tst lead (first B0 b.toNat) then 4 else 0)) (capOf p lead B0 b.toNat)
    (up_or h0 (shl16_low _) (four_low _)) (by rw [w28 _ 28 (by omega), or_mask (four_low _), or_mask (shl16_low _)])
  refine Q.mono (fun a _ => ?_) (fun _ _ _ e => e) fun _ _ q => q
  by_cases e : a = b.toNat
  · rw [ite_eq_left e, ite_eq_left (by omega), e]
  · rw [ite_eq_right e]
    by_cases e2 : a < b.toNat
    · rw [ite_eq_left e2, ite_eq_left (by omega)]
    · rw [ite_eq_right e2, ite_eq_right (by omega)]
theorem edges_step {b : UInt32} (hb : b.toNat < nb.toNat) {B H : ByteArray} (st : Edged p lead B0 nb.toNat b.toNat B H) :
    (edges p.slots raw num lead p.numSlots.toUInt32 nb b B H).H.size = 0 ∨
    ∃ B' H', edges p.slots raw num lead p.numSlots.toUInt32 nb b B H = edges p.slots raw num lead p.numSlots.toUInt32 nb (b + 1) B' H' ∧ Edged p lead B0 nb.toNat (b.toNat + 1) B' H' := by
  have hnb : nb.toNat < 2 ^ 27 := Nat.lt_of_le_of_lt G.tiles.nb_le G.pl.lt
  have hs := G.tiled.size
  have hpl := G.pl.lt
  have P := st.preds
  have hsz := P.size
  have e1 := succ_nat (x := b) (by omega)
  have hlt := G.tiles.lt _ hb
  have hstop := G.tiles.stop_num hb
  rw [edges, ite_eq_left (UInt32.lt_iff_toNat_lt.mpr hb)]; dsimp only
  -- the block behind
  have nx : (if b + 1 < nb then b + 1 else none32) = none32 ∨ (if b + 1 < nb then b + 1 else none32).toNat < nb.toNat := by
    split
    · rename_i h; exact .inr (lt_nat h)
    · exact .inl rfl
  have nxt : ∀ a < nb.toNat, first B0 a = stop B0 b.toNat → a = (if b + 1 < nb then b + 1 else none32).toNat := fun a ha e => by
    have h := G.tiles.behind ha hb e
    rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr (by omega))]; omega
  generalize (if b + 1 < nb then b + 1 else none32) = next at nx nxt ⊢
  -- its last slot
  have hen := ends_eq (b := b) B (by omega) (by omega)
  have eQ : hi32 (ends B b) - 1 = (stop B0 b.toNat - 1).toUInt32 := by
    apply UInt32.toNat_inj.mp
    have e : (hi32 (ends B b)).toNat = stop B0 b.toNat := by rw [hen.2, (P.ends _ hb).2]; rfl
    rw [pred_nat (by omega), e, nat_u32 (by omega)]
  have eL : (ends B b).toUInt32.toNat = first B0 b.toNat := by rw [hen.1, (P.ends _ hb).1]; rfl
  have hq : stop B0 b.toNat - 1 < p.numSlots := by omega
  have hqn : (stop B0 b.toNat - 1).toUInt32.toNat = stop B0 b.toNat - 1 := nat_u32 (by omega)
  have e28 : fld B b 28 = wordOf B b.toNat 28 := fld_eq (k := 28) B (by omega) (by decide)
  rw [eQ, lo_eq G.pl.toSized (by rw [hqn]; exact hq), hi_eq G.pl.toSized (by rw [hqn]; exact hq), hqn, bit_eq, eL, e28]
  have P1 := st.head G hb next
  generalize put (put (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) b 28
        (wordOf B b.toNat 28 ||| (ShiftLeft.shiftLeft (tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1) (16 : UInt32)) ||| (if tst lead (first B0 b.toNat) then 4 else 0)) = B1 at P1 ⊢
  have P2 : Preds B0 nb.toNat (fun a => if a < b.toNat + 1 then capOf p lead B0 a else 0) (fun c a => c < b.toNat ∧ Flow p B0 c a)
      (fun a => (first B0 a = p.entryPc ∨ ∃ c < b.toNat, Barr p B0 c a) ∨ (textCall raw (stop B0 b.toNat - 1).toUInt32 = true ∧ a = next.toNat))
      (if textCall raw (stop B0 b.toNat - 1).toUInt32 then barrier B1 next else B1) := by
    split
    · exact (P1.barrier hnb hs nx).mono (fun _ _ => rfl) (fun _ _ _ e => e) fun _ _ q => q.imp_right fun k => k.2
    · rename_i h; exact P1.mono (fun _ _ => rfl) (fun _ _ _ e => e) fun _ _ q => q.resolve_right fun k => h k.1
  generalize (if textCall raw (stop B0 b.toNat - 1).toUInt32 then barrier B1 next else B1) = B2 at P2 ⊢
  have r := G.turn (T := blockAt num p.numSlots.toUInt32 (target (stop B0 b.toNat - 1).toUInt32 (p.getSlotRaw (stop B0 b.toNat - 1)).1))
    (C := blockAt num p.numSlots.toUInt32 (p.getSlotRaw (stop B0 b.toNat - 1)).2.toUInt32) hb nx nxt (G.tiled.none _) (fun a ha e => G.name _ ha e) (G.tiled.none _) (fun a ha e => G.name _ ha e)
    st.whole st.lists P2 (edges p.slots raw num lead p.numSlots.toUInt32 nb (b + 1))
  unfold turn at r
  exact r

/-- `edges` goes over all blocks, or gives up with no lists. -/
theorem edges_all (f : Nat) : ∀ (b : UInt32) (B H : ByteArray), nb.toNat - b.toNat = f → b.toNat ≤ nb.toNat → Edged p lead B0 nb.toNat b.toNat B H →
    (edges p.slots raw num lead p.numSlots.toUInt32 nb b B H).H.size ≠ 0 →
    Edged p lead B0 nb.toNat nb.toNat (edges p.slots raw num lead p.numSlots.toUInt32 nb b B H).B (edges p.slots raw num lead p.numSlots.toUInt32 nb b B H).H := by
  induction f with
  | zero =>
    intro b B H hf hb st _
    have e : b.toNat = nb.toNat := by omega
    rw [edges, ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]; exact e ▸ st
  | succ f ih =>
    intro b B H hf hb st h0
    rcases edges_step G (by omega) st with h | ⟨B', H', e, st'⟩
    · exact absurd h h0
    · have e1 := succ_nat (x := b) (by have := nb.toNat_lt; omega)
      rw [e] at h0 ⊢; exact ih (b + 1) B' H' (by omega) (by omega) (e1 ▸ st') h0
end

end Trjitt.Ir.FlatOptimizer
