-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatTables

/-!
# What `tables` leaves
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

theorem tst_extract (t : ByteArray) (m q : Nat) (h : q / 8 < m) (hm : m ≤ t.size) : tst (t.extract 0 m) q = tst t q := by
  have hz : (t.extract 0 m).size = m := by rw [ByteArray.size_extract]; omega
  unfold tst BitSet.test; dsimp only
  rw [hz, ite_eq_left h, ite_eq_left (by omega)]
  have e : (t.extract 0 m).get! (q / 8) = t.get! (q / 8) := by
    show (t.extract 0 m).data[q / 8]! = t.data[q / 8]!
    have h1 : q / 8 < (t.extract 0 m).data.size := by show _ < (t.extract 0 m).size; omega
    have h2 : q / 8 < t.data.size := by show _ < t.size; omega
    rw [getElem!_pos (t.extract 0 m).data _ h1, getElem!_pos t.data _ h2]
    simp [ByteArray.data_extract]
  rw [e]

/-- The size test after `cut`. -/
theorem Made.size_iff {p : PackedIrProg} {v : ByteArray} {c : Cut} (h : Sized p) (m : Made p v c) :
    c.nb.toNat ≤ p.numSlots ∧ ((ShiftLeft.shiftLeft c.nb (5 : UInt32)) ≤ c.B.size.toUInt32 ↔ 32 * c.nb.toNat ≤ c.B.size) := by
  obtain ⟨pc, _, cu⟩ := m.cuts
  have hl := h.lt
  have le := cu.le.1; rw [num_nat h] at le
  refine ⟨le, ?_⟩
  rw [UInt32.le_iff_toNat_le, shl5 (by omega), nat_u32 m.room]

theorem Made.tiled {p : PackedIrProg} {v : ByteArray} {c : Cut} (h : Sized p) (m : Made p v c) (h0 : tst v 0 = true) (hs : 32 * c.nb.toNat ≤ c.B.size) :
    Tiled v p.numSlots.toUInt32 c.num c.B c.nb.toNat := by
  obtain ⟨pc, hp, cu⟩ := m.cuts
  exact cu.tiled (by rw [num_nat h]; exact h.lt) (by rw [num_nat h]; exact h.pos) h0 hp hs

/-! ## The table and the lists -/

theorem tables_ok (p : PackedIrProg) (h : Plain 19 p) (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (v lead raw : ByteArray) (own : Bool) (hv : Marked p v)
    (hl : lead.size = (setSize p.numSlots.toUInt32).toNat + 64 ∨ lead.size = (setSize p.numSlots.toUInt32).toNat + 88) (he : bit lead p.entryPc.toUInt32 = true)
    (hr : raw = p.rawText ∨ (raw = .empty ∧ CallsShown p)) :
    let t := tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots raw own v lead
    let q := withLead p (t.lead.extract 0 ((p.numSlots + 7) / 8))
    t.H.size ≠ 0 → Blocks q t.B t.nb.toNat ∧ Links q t.B t.H t.nb.toNat ∧ Clear t.B t.nb.toNat 0xF8 ∧ t.nb.toNat ≤ p.numSlots ∧
    (own = false → t.lead = lead) ∧ t.lead.size = lead.size ∧ (t.main = none32 ∨ t.main.toNat < t.nb.toNat) ∧
    ∀ i < p.numSlots, bit t.lead i.toUInt32 = true → bit lead i.toUInt32 = true ∨ (own = true ∧ p.getSlot i ≠ .empty) := by
  intro t q hH
  have hN := num_nat h.toSized
  have hlt := h.lt
  have hpos := h.pos
  have hee := h.entry
  have es : (setSize p.numSlots.toUInt32).toNat = 8 * ((p.numSlots + 63) / 64) := by rw [setSize_nat hn, hN]
  have n32 : ∀ q, q ≤ p.numSlots → q.toUInt32.toNat = q := fun q hq => nat_u32 (by omega)
  obtain ⟨v', lead', c, L, e⟩ := tables_laid h.toSized h.at_ hn p.entryPc.toUInt32 v lead raw own hv.size.2 (by omega)
  change (tables _ _ _ _ _ _ _ _).H.size ≠ 0 at hH
  show Blocks (withLead p ((tables _ _ _ _ _ _ _ _).lead.extract 0 _)) (tables _ _ _ _ _ _ _ _).B (tables _ _ _ _ _ _ _ _).nb.toNat ∧ Links (withLead p ((tables _ _ _ _ _ _ _ _).lead.extract 0 _)) (tables _ _ _ _ _ _ _ _).B (tables _ _ _ _ _ _ _ _).H (tables _ _ _ _ _ _ _ _).nb.toNat ∧
    Clear (tables _ _ _ _ _ _ _ _).B (tables _ _ _ _ _ _ _ _).nb.toNat 0xF8 ∧ (tables _ _ _ _ _ _ _ _).nb.toNat ≤ _ ∧ (_ → (tables _ _ _ _ _ _ _ _).lead = _) ∧ (tables _ _ _ _ _ _ _ _).lead.size = _ ∧
    ((tables _ _ _ _ _ _ _ _).main = _ ∨ (tables _ _ _ _ _ _ _ _).main.toNat < (tables _ _ _ _ _ _ _ _).nb.toNat) ∧ ∀ i < p.numSlots, bit (tables _ _ _ _ _ _ _ _).lead i.toUInt32 = true → _
  rw [e] at hH ⊢
  obtain ⟨hnb, hsz⟩ := L.made.size_iff h.toSized
  by_cases hs : (ShiftLeft.shiftLeft c.nb (5 : UInt32)) ≤ c.B.size.toUInt32
  · rw [ite_eq_left hs] at hH ⊢
    dsimp only at hH ⊢
    have hs := hsz.mp hs
    have T := L.made.tiled h.toSized (L.up 0 hpos (.inl rfl)) hs
    have G : Given p v' c.num raw c.B c.nb := {
      pl := h
      tiled := T
      leaves := fun q hq k => L.up _ hq (.inr (.inl (by have := hv.leaves q hq k; rwa [bit_eq, n32 _ (by omega)] at this)))
      jumps := fun q hq t ht a b => L.up _ ht (.inr (.inl (by have := hv.jumps q hq t ht a b; rwa [bit_eq, n32 _ (by omega)] at this)))
      callee := fun q hq k a b d => L.up _ b (.inr (.inl (by have := hv.callee q hq k a b d; rwa [bit_eq] at this)))
      raw := hr }
    have hent : tst v' p.entryPc = true := L.up _ hee (.inr (.inr (L.mono _ (by rwa [bit_eq, n32 _ (by omega)] at he))))
    have hmain := T.none p.entryPc.toUInt32
    have P0 : Preds c.B c.nb.toNat (fun _ => 0) (fun _ _ => False) (fun _ => False) c.B := {
      size := rfl
      ends := fun _ _ => ⟨rfl, rfl⟩
      high := fun a _ => by rw [T.rest a 28 (by omega) (by omega) rfl]; rfl
      into := fun _ _ _ => ⟨id, fun _ k => k.elim⟩
      from_ := fun a _ _ => by
        have d : degree c.B a = 0 := by unfold degree; rw [T.rest a 28 (by omega) (by omega) rfl]; rfl
        exact ⟨fun k => absurd d k, fun k => absurd (d.symm.trans k) (by decide)⟩ }
    have E0 : Edged p lead' c.B c.nb.toNat (0 : UInt32).toNat (barrier c.B (blockAt c.num p.numSlots.toUInt32 p.entryPc.toUInt32)) (fresh (ShiftLeft.shiftLeft c.nb (3 : UInt32)) 9) := {
      preds := (P0.barrier (by omega) hs hmain).mono (fun a _ => (ite_eq_right (Nat.not_lt_zero a)).symm) (fun _ _ _ k => absurd k.1 (Nat.not_lt_zero _)) fun a ha k => by
        rcases k with k | ⟨x, hx, _⟩
        · exact .inr (G.name _ ha (k.trans (n32 _ (by omega)).symm))
        · exact absurd hx (Nat.not_lt_zero _)
      lists := ⟨by rw [size_fresh _ _ (by rw [shl3 (by omega)]; show _ + 8 * 9 < _; omega), shl3 (by omega)]; omega, fun o => .inl (by rw [r32_fresh]; exact Nat.le_refl _), fun _ hc => absurd hc (Nat.not_lt_zero _)⟩
      whole := fun _ hc => absurd hc (Nat.not_lt_zero _) }
    have E := edges_all G _ 0 _ _ rfl (Nat.zero_le _) E0 hH
    have hle : (p.numSlots + 7) / 8 ≤ lead'.size := by rw [L.size]; omega
    obtain ⟨b1, b2, b3⟩ := E.blocks G (l := lead'.extract 0 ((p.numSlots + 7) / 8)) (fun t ht => tst_extract lead' _ t (by omega) hle) (fun t ht k => L.up t ht (.inr (.inr k))) hent
    refine ⟨b1, b2, b3, hnb, L.same, L.size, hmain, fun i hi k => ?_⟩
    rw [bit_eq, n32 _ (by omega)] at k ⊢; exact L.only i hi k
  · rw [ite_eq_right hs] at hH; exact absurd rfl hH

theorem tables_mono (p : PackedIrProg) (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (v lead raw : ByteArray) (own : Bool) (i : Nat)
    (hb : bit lead i.toUInt32 = true) : bit (tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots raw own v lead).lead i.toUInt32 = true := by
  rw [bit_eq] at hb ⊢
  unfold tables; dsimp only
  split
  · split <;> exact split_mono _ _ _ _ _ _ _ rfl _ hb
  · split <;> exact hb

/-! ## No block ends inside an `lddw`: the lists are there -/

/-- Start, end and size of the blocks are those of `B0`. -/
def SameEnds (B0 B : ByteArray) : Prop := B.size = B0.size ∧ ∀ b k, k = 0 ∨ k = 4 → wordOf B b k = wordOf B0 b k

theorem SameEnds.w64 {B0 B : ByteArray} (h : SameEnds B0 B) (b : UInt32) (x : UInt64) : SameEnds B0 (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) x) := by
  have e : (ShiftLeft.shiftLeft b (5 : UInt32) + 8).toNat = 32 * (b.toNat % 2 ^ 27) + 8 := by
    rw [SlabCursor.u32_add_toNat (k := 8) (by rw [shl5_mod]; show _ + 8 < _; omega), shl5_mod]; rfl
  exact ⟨(size_w64 _ _ _).trans h.1, fun a k hk => Eq.trans (by unfold wordOf FlatOptimizer.w64; rw [e]; exact read32_w64_ne _ _ _ _ (by omega)) (h.2 a k hk)⟩
theorem SameEnds.put {B0 B : ByteArray} (h : SameEnds B0 B) (b k x : UInt32) (hk : 8 ≤ k.toNat ∧ k.toNat ≤ 28) : SameEnds B0 (put B b k x) := by
  have e : (ShiftLeft.shiftLeft b (5 : UInt32) + k).toNat = 32 * (b.toNat % 2 ^ 27) + k.toNat := by
    rw [SlabCursor.u32_add_toNat (by rw [shl5_mod]; omega), shl5_mod]
  exact ⟨(size_put _ _ _ _).trans h.1, fun a j hj => Eq.trans (by unfold wordOf FlatOptimizer.put w32; rw [e]; exact baReadU32LE_write_disjoint _ _ _ _ (by omega)) (h.2 a j hj)⟩
theorem SameEnds.barrier {B0 B : ByteArray} (h : SameEnds B0 B) (b : UInt32) : SameEnds B0 (barrier B b) := by
  unfold FlatOptimizer.barrier; split
  · exact h
  · exact h.put _ _ _ (by decide)
theorem SameEnds.edge {B0 B : ByteArray} (h : SameEnds B0 B) (a b : UInt32) : SameEnds B0 (edge B a b) := by
  unfold FlatOptimizer.edge; dsimp only
  repeat' split
  all_goals first | exact h | exact (h.put _ _ _ (by decide)).put _ _ _ (by decide) | exact h.put _ _ _ (by decide)
theorem size_far (H : ByteArray) (b t : UInt32) : (far H b t).size = H.size := by
  unfold far; split
  · rfl
  · dsimp only; rw [size_w32, size_w32]

theorem edges_there {p : PackedIrProg} (h : Plain 19 p) {B0 : ByteArray} {nb : UInt32} (T : Tiles p.numSlots B0 nb.toNat) (hs : 32 * nb.toNat ≤ B0.size) (hw : ∀ c < nb.toNat, ∀ d w, p.getSlot (stop B0 c - 1) ≠ .lddw d w)
    (raw num lead : ByteArray) (f : Nat) : ∀ (b : UInt32) (B H : ByteArray), nb.toNat - b.toNat = f → SameEnds B0 B → (edges p.slots raw num lead p.numSlots.toUInt32 nb b B H).H.size = H.size := by
  have hl := h.lt
  have hnb := T.nb_le
  induction f with
  | zero =>
    intro b B H hf _
    rw [edges, ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]
  | succ f ih =>
    intro b B H hf st
    have hb : b.toNat < nb.toNat := by omega
    have e1 := succ_nat (x := b) (by omega)
    have hlt := T.lt _ hb
    have hstop := T.stop_num hb
    have hen := ends_eq (b := b) B (by omega) (by rw [st.1]; omega)
    have eQ : hi32 (ends B b) - 1 = (stop B0 b.toNat - 1).toUInt32 := by
      apply UInt32.toNat_inj.mp
      have e : (hi32 (ends B b)).toNat = stop B0 b.toNat := by rw [hen.2, st.2 _ 4 (.inr rfl)]; rfl
      rw [pred_nat (by omega), e, nat_u32 (by omega)]
    have hq : stop B0 b.toNat - 1 < p.numSlots := by omega
    have hqn : (stop B0 b.toNat - 1).toUInt32.toNat = stop B0 b.toNat - 1 := nat_u32 (by omega)
    have h6 : ¬ (tagOf (r64 p.slots (ShiftLeft.shiftLeft (hi32 (ends B b) - 1) (4 : UInt32))) == 6) = true := fun k => by
      rw [eQ, lo_eq h.toSized (by rw [hqn]; exact hq), hqn, (h.at_ _ hq).tag] at k
      have k := eq_of_beq k; have no := hw _ hb
      generalize p.getSlot (stop B0 b.toNat - 1) = op at k no
      cases op <;> first | exact absurd rfl (no _ _) | exact absurd k (by simp only [tagNo]; decide)
    rw [edges, ite_eq_left (UInt32.lt_iff_toNat_lt.mpr hb)]; dsimp only
    generalize (if b + 1 < nb then b + 1 else none32) = next
    have S1 := ((st.w64 b (next.toUInt64 ||| 0xFFFFFFFF00000000)).put b 16 none32 (by decide)).put b 28
      (fld B b 28 ||| (ShiftLeft.shiftLeft (tagOf (r64 p.slots (ShiftLeft.shiftLeft (hi32 (ends B b) - 1) (4 : UInt32)))) (16 : UInt32)) ||| (if bit lead (ends B b).toUInt32 then 4 else 0)) (by decide)
    generalize put (put (w64 B (ShiftLeft.shiftLeft b (5 : UInt32) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) b 28
      (fld B b 28 ||| (ShiftLeft.shiftLeft (tagOf (r64 p.slots (ShiftLeft.shiftLeft (hi32 (ends B b) - 1) (4 : UInt32)))) (16 : UInt32)) ||| (if bit lead (ends B b).toUInt32 then 4 else 0)) = B1 at S1 ⊢
    have S2 : SameEnds B0 (if textCall raw (hi32 (ends B b) - 1) then barrier B1 next else B1) := by
      split
      · exact S1.barrier _
      · exact S1
    generalize (if textCall raw (hi32 (ends B b) - 1) then barrier B1 next else B1) = B2 at S2 ⊢
    have go := fun B' H' (s : SameEnds B0 B') => ih (b + 1) B' H' (by omega) s
    rw [ite_eq_right h6]
    split
    · refine (go _ _ ?_).trans (size_far _ _ _)
      split
      · exact (S2.put _ _ _ (by decide)).edge _ _
      · exact ((S2.put _ _ _ (by decide)).edge _ _).edge _ _
    · split
      · exact (go _ _ ((S2.put _ _ _ (by decide)).edge _ _)).trans (size_far _ _ _)
      · split
        · exact (go _ _ (((S2.put _ _ _ (by decide)).barrier _).barrier _)).trans (size_far _ _ _)
        · split
          · exact go _ _ (S2.barrier _)
          · split
            · exact go _ _ (S2.put _ _ _ (by decide))
            · exact go _ _ (S2.edge _ _)

/-- The table is made for every program whose blocks start at operations, in particular for a verified one that is entered at an operation. -/
theorem tables_taken (p : PackedIrProg) (h : Plain 19 p) (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (hsm : p.numSlots < 2 ^ 26) (v lead raw : ByteArray) (own : Bool)
    (hv : ∀ q < p.numSlots, bit v q.toUInt32 = true ∨ bit lead q.toUInt32 = true → p.getSlot q ≠ .empty) (h0 : p.getSlot 0 ≠ .empty)
    (hl : lead.size = (setSize p.numSlots.toUInt32).toNat + 64 ∨ lead.size = (setSize p.numSlots.toUInt32).toNat + 88) (hs : (setSize p.numSlots.toUInt32).toNat ≤ v.size) :
    (tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots raw own v lead).H.size ≠ 0 := by
  have hN := num_nat h.toSized
  have hpos := h.pos
  have es : (setSize p.numSlots.toUInt32).toNat = 8 * ((p.numSlots + 63) / 64) := by rw [setSize_nat hn, hN]
  have n32 : ∀ q, q ≤ p.numSlots → q.toUInt32.toNat = q := fun q hq => nat_u32 (by omega)
  obtain ⟨v', lead', c, L, e⟩ := tables_laid h.toSized h.at_ hn p.entryPc.toUInt32 v lead raw own hs (by omega)
  obtain ⟨hnb, hsz⟩ := L.made.size_iff h.toSized
  have hfit := L.made.fits hsm
  have T := L.made.tiled h.toSized (L.up 0 hpos (.inl rfl)) hfit
  have Ti : Tiles p.numSlots c.B c.nb.toNat := by have t := T.toTiles; rwa [hN] at t
  rw [e, ite_eq_left (hsz.mpr hfit)]; dsimp only
  have whole : ∀ b < c.nb.toNat, ∀ d w, p.getSlot (stop c.B b - 1) ≠ .lddw d w := fun b hb d w o => by
    have h1 := Ti.lt b hb; have h2 := Ti.stop_num hb
    obtain ⟨h3, h4⟩ := h.wide _ (by omega) d w o
    rw [show stop c.B b - 1 + 1 = stop c.B b by omega] at h3 h4
    have hb1 : b + 1 < c.nb.toNat := by
      by_cases k : b + 1 < c.nb.toNat
      · exact k
      · have := Ti.last; rw [show c.nb.toNat - 1 = b by omega] at this; omega
    have m := T.only _ hb1
    rw [← Ti.next b hb1] at m
    rcases L.why _ h3 m with k | k | k | k
    · exact h0 (k ▸ h4)
    · exact hv _ h3 (.inl (by rw [bit_eq, n32 _ (by omega)]; exact k)) h4
    · exact hv _ h3 (.inr (by rw [bit_eq, n32 _ (by omega)]; exact k)) h4
    · exact k h4
  have st : SameEnds c.B c.B := ⟨rfl, fun _ _ _ => rfl⟩
  rw [edges_there h Ti hfit whole raw c.num lead' _ 0 _ _ rfl (st.barrier _), size_fresh _ _ (by rw [shl3 (by omega)]; show _ + 8 * 9 < _; omega)]
  show _ + 8 * 9 ≠ 0; omega

#trjitt_verify_axioms tables_ok
#trjitt_verify_axioms tables_mono
#trjitt_verify_axioms tables_taken

end Trjitt.Ir.FlatOptimizer
