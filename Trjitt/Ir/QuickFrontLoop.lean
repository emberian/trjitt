import Trjitt.Ir.QuickFrontKinds5
import Trjitt.Ir.QuickFrontText

/-! # The loop of `lower` -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n Trjitt.Ir.FusedPipeline.Walk.count from Trjitt.Ir.FrameWindowScan

theorem offAt_eq {T : ByteArray} {n pc : UInt32} (h : In T n pc) : offAt T pc h = offT T pc.toNat := by
  obtain ⟨e, l⟩ := text_at (k := 2) h.lt h.small h.size (by decide)
  have e : ((pc ◁ 3) + 2).toUSize.toNat = 8 * pc.toNat + 2 := e
  have := h.small; have := h.size
  unfold offAt offT
  rw [rd2_eq _ (by rw [e]; omega), e]
theorem immAt_eq {T : ByteArray} {n pc : UInt32} (h : In T n pc) : immAt T pc h = immT T pc.toNat := by
  obtain ⟨e, l⟩ := text_at (k := 4) h.lt h.small h.size (by decide)
  have e : ((pc ◁ 3) + 4).toUSize.toNat = 8 * pc.toNat + 4 := e
  have := h.small; have := h.size
  unfold immAt immT
  rw [rd4_eq _ (by rw [e]; omega), e]

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R : Lowered p1 mprot}

/-- A slab that is main's, with the macros written over it. -/
def Fin' (C : Ctx) {p1 : PackedIrProg} {mprot : BitSet} (R : Lowered p1 mprot) (x : ByteArray) : Prop :=
  x.size = 16 * C.n ∧ ∀ q < C.n, (loW x q, hiW x q) = withMac C.M (loW R.1 q, hiW R.1 q) q

theorem fin_of {s : Lowered p1 mprot} {pc g b : UInt32} {m lw : UInt64} {t outb : ByteArray} (Y : MainOk C W) (I : Inv C W R pc m lw g t outb b s) (hb : b.toNat = C.n) : Fin' C R outb := by
  have hR : R = s := at_end I.at' (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; rw [Y.count, Y.num] at this; omega)
  rw [hR]
  exact ⟨I.size, fun q hq => I.done q (by omega)⟩

/-- The mask behind the barrier of a leader. -/
theorem here {s : Lowered p1 mprot} {pc g b : UInt32} {m lw lw1 : UInt64} {t outb bar : ByteArray} (P : C.Ok) (I : Inv C W R pc m lw g t outb b s) (hlt : pc.toNat < C.n)
    (hbar : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32)
    (hw : ∀ q < C.n, q / 64 = pc.toNat / 64 → bit lw1 q.toUInt32.toUInt64 = C.L.test q)
    (hgo : C.L.test pc.toNat = true → b.toNat < pc.toNat → quickLoadContinuation C.L s.1 pc = true) :
    Here C W R pc m (if (C.L.test pc.toNat && bitAt bar pc) = true then 0 else m) lw1 g t outb b s := by
  have ep : pc.toNat.toUInt32 = pc := UInt32.ofNat_toNat
  have hc : C.cur pc.toNat = _ := cur_eq P C.hcr hlt (I.op hlt)
  have hbp := hbar _ hlt
  rw [ep] at hbp hc
  refine ⟨P, { I with word := fun _ => hw }, hlt, hgo, hw, ?_, ?_, ?_⟩
  · rw [hc, ← hbp]
    by_cases h : (C.L.test pc.toNat && bitAt bar pc) = true
    · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; exact rel_zero t
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; exact I.rel
  · split
    · decide
    · exact I.low
  · split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hr : reach C.M pc.toNat ≤ pc.toNat := by
        apply Classical.byContradiction
        intro hc
        have := (inside P (Nat.le_of_lt hlt) (by omega)).2.1
        rw [h.1] at this; cases this
      have := zero_top pc.toNat
      omega
    · exact I.mac

theorem lower_fin (P : C.Ok) (Y : MainOk C W) (hb : (table C.ver).size = 1024) {bar : ByteArray}
    (hbar : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32) (hn : C.n.toUInt32.toNat < 2 ^ 27) (ht : C.T.size = 8 * C.n.toUInt32.toNat) :
    ∀ k pc m lw g t outb b s, 2 * (C.n - pc.toNat) + (if g = C.n.toUInt32 then 0 else 1) = k → Inv C W R pc m lw g t outb b s → (b.toNat < C.n → C.L.test b.toNat = true) →
      Fin' C R (lower C.T (table C.ver) hb C.lead bar C.n.toUInt32 hn ht (configOf C.ver C.cfg C.hcr) pc m lw g t outb) := by
  have hsm := P.small
  have hN : C.n.toUInt32.toNat = C.n := toUInt32_toNat (by omega)
  have hwin : (configOf C.ver C.cfg C.hcr &&& 0x10000 != 0) = C.win10 := by rw [cf_win]; unfold Ctx.win10; cases C.cfg.enableStackFrameGaps <;> rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro pc m lw g t outb b s hk I hbl
  have hle := I.le
  have hge : ∀ g : UInt32, g.toNat = C.n ↔ g = C.n.toUInt32 := fun g => ⟨fun h => UInt32.toNat_inj.mp (by rw [hN, h]), fun h => by rw [h, hN]⟩
  by_cases hlt : pc.toNat < C.n
  · have hltU : pc < C.n.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by rw [hN]; exact hlt)
    have ih' : ∀ pc' m' lw' g' t' out' b' s', pc.toNat < pc'.toNat ∨ (pc' = pc ∧ g' = C.n.toUInt32 ∧ g ≠ C.n.toUInt32) → Inv C W R pc' m' lw' g' t' out' b' s' →
        (b'.toNat < C.n → C.L.test b'.toNat = true) →
        Fin' C R (lower C.T (table C.ver) hb C.lead bar C.n.toUInt32 hn ht (configOf C.ver C.cfg C.hcr) pc' m' lw' g' t' out') := by
      intro pc' m' lw' g' t' out' b' s' hd I' hb'
      refine ih _ ?_ pc' m' lw' g' t' out' b' s' rfl I' hb'
      have := I'.le
      rcases hd with h | ⟨rfl, rfl, h⟩
      · split <;> split at hk <;> omega
      · rw [ite_eq_right h] at hk; rw [ite_eq_left rfl]; omega
    clear ih
    rw [lower, dite_eq_left hltU]
    generalize lower C.T (table C.ver) hb C.lead bar C.n.toUInt32 hn ht (configOf C.ver C.cfg C.hcr) = L at ih' ⊢
    have hIn : In C.T C.n.toUInt32 pc := ⟨hltU, hn, ht⟩
    have ep : pc.toNat.toUInt32 = pc := UInt32.ofNat_toNat
    have p1' : (pc + 1).toNat = pc.toNat + 1 := add_nat (k := 1) (by decide) (by omega)
    have p2' : (pc + 2).toNat = pc.toNat + 2 := add_nat (k := 2) (by decide) (by omega)
    have next1 : ∀ {m' lw' g' t' out' b' s'}, (b'.toNat < C.n → C.L.test b'.toNat = true) → Inv C W R (pc + 1) m' lw' g' t' out' b' s' → Fin' C R (L (pc + 1) m' lw' g' t' out') :=
      fun h1 h2 => ih' _ _ _ _ _ _ _ _ (.inl (by omega)) h2 h1
    have h63 : ∀ x : UInt32, (x &&& 63).toNat = x.toNat % 64 := fun x => by
      rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    dsimp only
    have hw : ∀ q < C.n, q / 64 = pc.toNat / 64 → bit (if (pc &&& 63 == 0) = true then leadWord C.lead pc else lw) q.toUInt32.toUInt64 = C.L.test q := by
      intro q hq hd
      split
      · exact leadWord_bit C.n C.lead P.leadSize (by omega) pc hle q hq hd
      · rename_i h
        refine I.word (fun h0 => h ?_) q hq hd
        rw [beq_iff_eq]; apply UInt32.toNat_inj.mp; rw [h63, h0]; rfl
    generalize (if (pc &&& 63 == 0) = true then leadWord C.lead pc else lw) = lw1 at hw ⊢
    have hbit : bit lw1 pc.toUInt64 = C.L.test pc.toNat := by have := hw pc.toNat hlt rfl; rwa [ep] at this
    simp only [hbit]
    have hgoes : C.L.test pc.toNat = true → b.toNat < pc.toNat →
        goesOn C.T (table C.ver) hb C.lead bar t outb C.n.toUInt32 pc (if bitAt bar pc = true then 0 else m) = quickLoadContinuation C.L s.1 pc := by
      intro h1 h2
      have H := here (lw1 := lw1) P { I with word := fun _ => hw } hlt hbar hw (s := s)
      refine goes_same P I (Y.size s) hlt h2 hb ?_ hbar
      have hc : C.cur pc.toNat = _ := cur_eq P C.hcr hlt (I.op hlt)
      have hbp := hbar _ hlt
      rw [ep] at hbp hc
      rw [hc, ← hbp]
      by_cases h : bitAt bar pc = true
      · rw [ite_eq_left h, ite_eq_left ⟨h1, h⟩]; exact rel_zero t
      · rw [ite_eq_right h, ite_eq_right (fun x => h x.2)]; exact I.rel
    by_cases hf : (C.L.test pc.toNat && g != C.n.toUInt32 && !goesOn C.T (table C.ver) hb C.lead bar t outb C.n.toUInt32 pc (if bitAt bar pc = true then 0 else m)) = true
    · rw [dite_eq_left hf]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
      obtain ⟨⟨f1, f2⟩, f3⟩ := hf
      have hg := bne_iff_ne.mp f2
      have hg' : g.toNat ≠ C.n := fun h => hg ((hge g).mp h)
      obtain ⟨g1, g2⟩ := I.first.resolve_left hg'
      rw [hgoes f1 (by omega)] at f3
      obtain ⟨s', I'⟩ := Inv.flushed P Y { I with word := fun _ => hw } (hbl (by omega)) (fun _ => ⟨f1, f3⟩) hg' hwin
      exact ih' _ _ _ _ _ _ _ _ (.inr ⟨rfl, rfl, hg⟩) I' (fun _ => f1)
    · rw [dite_eq_right hf]
      have hH : ∃ b' s', Here C W R pc m (if (C.L.test pc.toNat && bitAt bar pc) = true then 0 else m) lw1 g t outb b' s' ∧ (b'.toNat < C.n → C.L.test b'.toNat = true) := by
        by_cases hq : C.L.test pc.toNat = true ∧ b.toNat < pc.toNat ∧ quickLoadContinuation C.L s.1 pc = false
        · obtain ⟨q1, q2, q3⟩ := hq
          have hg : g = C.n.toUInt32 := by
            apply Classical.byContradiction
            intro hg
            apply hf
            rw [hgoes q1 q2, q1, q3, show (g != C.n.toUInt32) = true from bne_iff_ne.mpr hg]; rfl
          obtain ⟨s', I'⟩ := I.quiet P Y q2 (hbl (by omega)) (fun _ => ⟨q1, q3⟩) ((hge g).mpr hg)
          exact ⟨pc, s', here P I' hlt hbar hw (fun _ h => absurd h (Nat.lt_irrefl _)), fun _ => q1⟩
        · refine ⟨b, s, here P I hlt hbar hw (fun h1 h2 => ?_), hbl⟩
          apply Classical.byContradiction
          intro h3
          exact hq ⟨h1, h2, Bool.eq_false_iff.mpr h3⟩
      obtain ⟨b', s', H, hb'⟩ := hH
      clear hf hgoes hbl I
      generalize (if (C.L.test pc.toNat && bitAt bar pc) = true then 0 else m) = m1 at H ⊢
      have e1 : QuickFront.opcAt C.T pc hIn = opcT C.T pc.toNat := Text.opcAt_eq hIn
      have e2 : regsAt C.T pc hIn = regsT C.T pc.toNat := Text.regsAt_eq hIn
      have eK : ∀ o, kindOf (table C.ver) hb o = kindE C.ver o := fun o => (table_read C.ver hb o).1
      have eW : ∀ o, widthOf (table C.ver) hb o = ((entryOf C.ver o) ▷ 8).toUInt8.toUInt32 := fun o => (table_read C.ver hb o).2.1
      have eH : ∀ o, headOf (table C.ver) hb o = headE C.ver o := fun o => (table_read C.ver hb o).2.2
      simp only [e1, e2, eK, eW, eH, immAt_eq hIn, offAt_eq hIn, throughCopy]
      have K := kindOk C.ver (opcT C.T pc.toNat)
      have cases17 : ∀ k : UInt8, k ≤ 16 → k < 3 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 :=
        u8_all (by decide +kernel)
      rcases cases17 _ K.le16 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
      · -- an access
        have X := next1 hb' (H.acc k rfl)
        simp only [hge g] at X
        rw [ite_eq_left k]
        unfold accWord at X
        dsimp only at X ⊢
        by_cases c1 : bit m1 (if (kindE C.ver (opcT C.T pc.toNat) == 0) = true then regsT C.T pc.toNat ▷ 4 else regsT C.T pc.toNat &&& 15).toUInt64 = true
        · simp only [c1, ↓reduceIte] at X ⊢
          simpa only [Bool.and_eq_true, beq_iff_eq, and_comm] using X
        · simp only [c1, ↓reduceIte, Bool.false_eq_true] at X ⊢
          by_cases c2 : ((if (kindE C.ver (opcT C.T pc.toNat) == 0) = true then regsT C.T pc.toNat ▷ 4 else regsT C.T pc.toNat &&& 15) == 10 && framed (configOf C.ver C.cfg C.hcr) (signed (offT C.T pc.toNat)) ((entryOf C.ver (opcT C.T pc.toNat)) ▷ 8).toUInt8.toUInt32) = true
          · simp only [c2, ↓reduceIte, Bool.false_eq_true, and_false] at X ⊢; exact X
          · simp only [c2, ↓reduceIte, Bool.false_eq_true] at X ⊢
            simpa only [Bool.and_eq_true, beq_iff_eq] using X
      · simp only [k]; exact next1 hb' (H.k3 k)
      · simp only [k]; exact next1 hb' (H.k4 k)
      · simp only [k]; exact next1 hb' (H.k5 k)
      · simp only [k]; exact next1 hb' (H.k6 k)
      · simp only [k]; exact next1 hb' (H.k7 k)
      · -- a copy
        have hop := K.k8.mp k
        have ask := mac_ask H _ rfl
        rw [show (if (opcT C.T pc.toNat == 0xbf) = true then opcOr C.T (pc + 1) &&& 0x8F == 7 else true) = (opcOr C.T (pc + 1) &&& 0x8F == 7) by rw [hop]; rfl] at ask
        rw [ask]
        obtain ⟨x1, x2, x3⟩ := H.k8 hop rfl rfl rfl
        have n : ¬ kindE C.ver (opcT C.T pc.toNat) < 3 := by rw [k]; decide
        simp only [k]
        by_cases c1 : regsT C.T pc.toNat ▷ 4 = 10
        · have X := next1 hb' (x1 c1)
          simp only [c1] at X ⊢; exact X
        · have c1' : (regsT C.T pc.toNat ▷ 4 == 10) = false := beq_eq_false_iff_ne.mpr c1
          by_cases c2 : bit (if (macAt C.T C.lead C.n pc.toNat == 0) = true then m1 else (m1 &&& 0xFFFFFFFF) ||| ((pc.toUInt64 + ((macAt C.T C.lead C.n pc.toNat ▷ 16) &&& 15)) ◁ 32))
              (regsT C.T pc.toNat ▷ 4).toUInt64 = true
          · have X := next1 hb' (x2 c1 c2); simp only [c1', c2]; exact X
          · have X := next1 hb' (x3 c1 c2); simp only [c1', c2]; exact X
      · -- a sum
        have hop := K.k9.mp k
        simp only [k]
        by_cases c0 : regsT C.T pc.toNat &&& 15 = 10
        · simp only [c0]; exact next1 hb' (H.bump hop c0)
        · have c0' : (regsT C.T pc.toNat &&& 15 == 10) = false := beq_eq_false_iff_ne.mpr c0
          have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => c0 h.2)
          simp only [c0', show ((9 : UInt8) == 10) = false by decide]
          by_cases c1 : bit m1 (regsT C.T pc.toNat &&& 15).toUInt64 = true
          · by_cases c2 : moved t (regsT C.T pc.toNat &&& 15).toUInt32 false (immT C.T pc.toNat) = 0x80000000
            · simp only [c1, c2]; exact next1 hb' (H.sum_out false (.inl ⟨rfl, k⟩) hd (fun h => h.2 c2))
            · simp only [c1, beq_eq_false_iff_ne.mpr c2]; exact next1 hb' (H.sum_in false (.inl ⟨rfl, k⟩) hd c1 c2)
          · simp only [c1]; exact next1 hb' (H.sum_out false (.inl ⟨rfl, k⟩) hd (fun h => c1 h.1))
      · -- a difference
        have hop := (K.k10 k).1
        have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => by rw [hop] at h; exact absurd h.1 (by decide))
        have c0' : (regsT C.T pc.toNat &&& 15 == 10) = false := not10 hd
        simp only [k, c0', show ((10 : UInt8) == 10) = true by decide]
        by_cases c1 : bit m1 (regsT C.T pc.toNat &&& 15).toUInt64 = true
        · by_cases c2 : moved t (regsT C.T pc.toNat &&& 15).toUInt32 true (immT C.T pc.toNat) = 0x80000000
          · simp only [c1, c2]; exact next1 hb' (H.sum_out true (.inr ⟨rfl, k⟩) hd (fun h => h.2 c2))
          · simp only [c1, beq_eq_false_iff_ne.mpr c2]; exact next1 hb' (H.sum_in true (.inr ⟨rfl, k⟩) hd c1 c2)
        · simp only [c1]; exact next1 hb' (H.sum_out true (.inr ⟨rfl, k⟩) hd (fun h => c1 h.1))
      iterate 2
        · -- a shift
          have hop : opcT C.T pc.toNat = 0x67 ∨ opcT C.T pc.toNat = 0x77 := by first | exact .inl (K.k11.mp k) | exact .inr (K.k12.mp k)
          have ask := mac_ask H _ rfl
          rw [show (if (opcT C.T pc.toNat == 0xbf) = true then opcOr C.T (pc + 1) &&& 0x8F == 7 else true) = true by rcases hop with h | h <;> rw [h] <;> rfl, Bool.and_true] at ask
          have hm : (if (decide (pc + 1 < C.n.toUInt32) && regsOr C.T (pc + 1) &&& 15 == regsT C.T pc.toNat &&& 15 && !bitAt C.lead (pc + 1) && decide ((m1 ▷ 32).toUInt32 ≤ pc)) = true then
              macroLo C.T C.lead C.n.toUInt32 pc (wordAt C.T pc) (wordAt C.T (pc + 1)) else 0) = if ((m1 ▷ 32).toUInt32 ≤ pc) then macAt C.T C.lead C.n pc.toNat else 0 := by
            rw [← ask]
            by_cases c : (m1 ▷ 32).toUInt32 ≤ pc
            · rw [decide_eq_true c, Bool.and_true, ite_eq_left c]
            · rw [decide_eq_false c, Bool.and_false, ite_eq_right c, ite_eq_right Bool.false_ne_true]
          obtain ⟨x1, x2⟩ := H.k11 hop rfl
          simp only [k, hm]
          by_cases c : (if ((m1 ▷ 32).toUInt32 ≤ pc) then macAt C.T C.lead C.n pc.toNat else 0) = 0
          · have X := next1 hb' (x1 c); simp only [c]; exact X
          · have X := next1 hb' (x2 c); simp only [beq_eq_false_iff_ne.mpr c]; exact X
      · -- a call
        have v3 : (verOf (configOf C.ver C.cfg C.hcr) == 3) = (C.ver == .v3) := by rw [cf_ver]; generalize C.ver = v; cases v <;> decide
        have X := next1 hb' (H.k13 k)
        simp only [k, v3, cf_hcr]
        by_cases c : (regsT C.T pc.toNat ▷ 4 == 1 || (regsT C.T pc.toNat ▷ 4 != 0 && C.ver == .v3)) = true
        · simp only [c, ↓reduceIte] at X ⊢
          cases hh : C.hcr <;> simp only [hh] at X ⊢ <;> exact X
        · simp only [c, ↓reduceIte, Bool.false_eq_true] at X ⊢; exact X
      · -- a wide constant
        obtain ⟨a1, _⟩ := (P.fine _ hlt).wide (K.k14.mp k)
        have hw' : (pc.toNat + 2) % 64 ≠ 0 → ∀ q < C.n, q / 64 = (pc.toNat + 2) / 64 →
            bit (if ((pc + 2) &&& 63 == 1) = true then leadWord C.lead (pc + 2) else lw1) q.toUInt32.toUInt64 = C.L.test q := by
          intro h0 q hq hd
          split
          · exact leadWord_bit C.n C.lead P.leadSize (by omega) (pc + 2) (by rw [p2']; omega) q hq (by rw [p2']; exact hd)
          · rename_i h
            have : (pc.toNat + 2) % 64 ≠ 1 := fun h1 => h (beq_iff_eq.mpr (UInt32.toNat_inj.mp (by rw [h63, p2', h1]; rfl)))
            exact hw q hq (by omega)
        have ei : (wordAt C.T (pc + 1) ▷ 32).toUInt32 = immT C.T (pc.toNat + 1) := by
          have := (word_fields C.T (pc.toNat + 1) (by have := P.size; omega) (by omega)).2.2.2
          rw [show (pc.toNat + 1).toUInt32 = pc + 1 by rw [← p1']; exact UInt32.ofNat_toNat] at this
          rw [this]; exact UInt32.toUInt32_toUInt64 _
        have X := ih' _ _ _ _ _ _ _ _ (.inl (by rw [p2']; omega)) (H.k14 k hw') hb'
        simp only [k, ei]; exact X
      · -- an indirect call
        have v3 : (verOf (configOf C.ver C.cfg C.hcr) == 3) = (C.ver == .v3) := by rw [cf_ver]; generalize C.ver = v; cases v <;> decide
        have v2 : (verOf (configOf C.ver C.cfg C.hcr) == 2) = (C.ver == .v2) := by rw [cf_ver]; generalize C.ver = v; cases v <;> decide
        simp only [k, v3, v2]; exact next1 hb' (H.k15 k)
      · simp only [k]; exact next1 hb' (H.k16 k)
  · have hpc : pc = C.n.toUInt32 := UInt32.toNat_inj.mp (by omega)
    rw [lower, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]
    by_cases hg : g = C.n.toUInt32
    · rw [ite_eq_right (by rw [hg]; simp)]
      by_cases hbp : b.toNat < pc.toNat
      · obtain ⟨s', I'⟩ := I.quiet P Y hbp (hbl (by omega)) (fun h => absurd h hlt) ((hge g).mpr hg)
        exact fin_of Y I' (by omega)
      · have := I.ble
        exact fin_of Y I (by omega)
    · rw [ite_eq_left (bne_iff_ne.mpr hg)]
      have hg' : g.toNat ≠ C.n := fun h => hg ((hge g).mp h)
      obtain ⟨g1, g2⟩ := I.first.resolve_left hg'
      obtain ⟨s', I'⟩ := I.flushed P Y (hbl (by omega)) (fun h => absurd h hlt) hg' hwin
      dsimp only
      rw [hpc] at I'
      exact fin_of Y I' (by omega)

end
end Trjitt.Ir.QuickFront.Fuse
