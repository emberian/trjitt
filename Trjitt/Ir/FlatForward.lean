-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdLeave
import Trjitt.Tactics.OpenPrivate

/-!
# `forward` keeps the program

The walk over all blocks, and from what it leaves the equality of the two runs.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

open_private Trjitt.Ir.FusedPipeline.stepOpView_fusedFrameWinRel from Trjitt.Ir.FusedPipeline

section
variable {p : PackedIrProg} {B0 : ByteArray} {nb : Nat} {C : Ctx} (E : Env0 p B0 nb C)
include E

/-! ## The end of a block -/

omit E in
theorem code_inj {a b : IrOpView} (ha : a.WellFormed) (hb : b.WellFormed) (h : a.encodeSlot = b.encodeSlot) : a = b := by
  rw [← IrOpView.decodeSlot_encodeSlot a ha, ← IrOpView.decodeSlot_encodeSlot b hb, h]
omit E in
theorem access_wf {op : IrOpView} (h : IsAccess op) : op.WellFormed := by cases op <;> first | trivial | exact h.elim

theorem Env0.nb_small : nb < 2 ^ 24 := Nat.lt_of_le_of_lt E.blocks.count E.small

/-- Records that stay, and flags that stay, keep what holds at the starts of blocks. -/
theorem Entered.on {X X' B B' : ByteArray} {t : Nat} {K : VmState → Prop} (ht : t < nb) (h : Entered p B0 C X B t K) (hw : ∀ a < nb, Left B a → WfX X (recW B a)) (hs : X.size ≤ X'.size)
    (hk : ∀ b n, b + n ≤ X.size → Copied X' b X b n) (hl : ∀ a < nb, Left B a → Left B' a ∧ recW B' a = recW B a) : Entered p B0 C X' B' t K := by
  obtain ⟨n1, n2⟩ := E.blocks.from_ t ht h.deg
  refine ⟨h.deg, h.lead, fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨g1, g2⟩ := h.first hd
    obtain ⟨l1, l2⟩ := hl _ (n1 hd) g1
    exact ⟨l1, fun vm hx => g2 vm (((hw _ (n1 hd) g1).kept hs hk).2 _ _ |>.mpr (l2 ▸ hx))⟩
  · obtain ⟨g1, g2⟩ := h.second hd
    obtain ⟨l1, l2⟩ := hl _ (n2 hd) g1
    exact ⟨l1, fun vm hx => g2 vm (((hw _ (n2 hd) g1).kept hs hk).2 _ _ |>.mpr (l2 ▸ hx))⟩

theorem block_end {G : Nat → VmState → Prop} {i b e : UInt32} {c o l k : UInt64} {live : UInt32} {s F X T B : ByteArray} (hi : i.toNat ≤ nb) (hB : Base p B0 nb C G b.toNat i.toNat s X B)
    (hC : Cur p B0 nb C G b.toNat e e c o l k live s F X T B) :
    ∃ s' X' T' B', forward C i b e e c o l k live s F X T B = Next C i s' F X' T' B' ∧ Base p B0 nb C G nb (i.toNat + 1) s' X' B' ∧ (∀ n, Runs T' 0 n n) ∧ seen T' = 0 := by
  have hnb := E.nb_small
  have hsm := E.small
  have he := hC.end_
  have hlt := E.blocks.lt _ hC.lt
  have hstop := E.blocks.stop_le hC.lt
  have hbs := E.blocks.size
  have he0 : e ≠ 0 := fun h => by rw [h] at he; have : (0 : UInt32).toNat = 0 := rfl; omega
  refine ⟨_, _, _, _, end_next C i b e c o l k live s F X T B he0, ?_⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := close_runs hC.runs (by omega) s (by rw [hB.ssize, E.plain.slots]; omega)
  refine ⟨?_, r1, r2⟩
  generalize (if (r32 T 4 == 0) = true then s else windows (if (r32 T 4 == 0) = true then T else assign (r32 T 0) 0 none32 none32 T) (r32 T 4) 0 s) = s' at r3 r4 r5 ⊢
  clear r1 r2
  -- the table of blocks
  have hb26 : b.toNat < 2 ^ 26 := by have := hC.lt; omega
  have hbsz : 32 * b.toNat + 32 ≤ B.size := by rw [hB.bsize]; have := hC.lt; omega
  have hx : fld B b 28 = wordOf B0 b.toNat 28 := (fld_word B hb26 (by decide)).trans (hB.keep _ hC.lt hC.new)
  have hx0 := E.clear b.toNat hC.lt
  have hP : X.size.toUInt32.toNat = X.size := by have := hB.xsize; show X.size % 2 ^ 32 = _; omega
  have hB' : ∃ B', (if (c ||| o ||| l ||| k != 0) = true then put (put B b 16 X.size.toUInt32) b 28 (fld B b 28 ||| 48) else put B b 28 (fld B b 28 ||| 16)) = B' ∧ B'.size = B0.size ∧
      (∀ a < nb, ∀ j, j % 4 = 0 → j ≤ 28 → a ≠ b.toNat → wordOf B' a j = wordOf B a j) ∧ (∀ j, j % 4 = 0 → j ≤ 24 → j ≠ 16 → wordOf B' b.toNat j = wordOf B b.toNat j) ∧
      ((c ||| o ||| l ||| k != 0) = true ∧ recW B' b.toNat = X.size.toUInt32 ∧ wordOf B' b.toNat 28 = fld B b 28 ||| 48 ∨ (c ||| o ||| l ||| k != 0) = false ∧ wordOf B' b.toNat 28 = fld B b 28 ||| 16) := by
    refine ⟨_, rfl, ?_⟩
    cases hs : (c ||| o ||| l ||| k != 0) with
    | false =>
      rw [ite_eq_right (by decide)]
      refine ⟨by rw [put_size]; exact hB.bsize, fun a ha j h1 h2 hne => ?_, fun j h1 h2 h3 => ?_, .inr ⟨rfl, ?_⟩⟩
      · rw [put_word B hb26 (by decide) hbsz a j (by decide) h1 (by omega), ite_eq_right (fun h => hne h.1)]
      · rw [put_word B hb26 (by decide) hbsz _ j (by decide) h1 (by omega), ite_eq_right (fun h => by have := h.2; have : (28 : UInt32).toNat = 28 := rfl; omega)]
      · rw [put_word B hb26 (by decide) hbsz _ 28 (by decide) (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
    | true =>
      rw [ite_eq_left rfl]
      have hsz2 : 32 * b.toNat + 32 ≤ (put B b 16 X.size.toUInt32).size := by rw [put_size]; exact hbsz
      refine ⟨by rw [put_size, put_size]; exact hB.bsize, fun a ha j h1 h2 hne => ?_, fun j h1 h2 h3 => ?_, .inl ⟨rfl, ?_, ?_⟩⟩
      · rw [put_word _ hb26 (by decide) hsz2 a j (by decide) h1 (by omega), ite_eq_right (fun h => hne h.1), put_word B hb26 (by decide) hbsz a j (by decide) h1 (by omega), ite_eq_right (fun h => hne h.1)]
      · rw [put_word _ hb26 (by decide) hsz2 _ j (by decide) h1 (by omega), ite_eq_right (fun h => by have := h.2; have : (28 : UInt32).toNat = 28 := rfl; omega),
          put_word B hb26 (by decide) hbsz _ j (by decide) h1 (by omega), ite_eq_right (fun h => h3 h.2)]
      · unfold recW
        rw [put_word _ hb26 (by decide) hsz2 _ 16 (by decide) (by decide) (by decide), ite_eq_right (fun h => absurd h.2 (by decide)), put_word B hb26 (by decide) hbsz _ 16 (by decide) (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
      · rw [put_word _ hb26 (by decide) hsz2 _ 28 (by decide) (by decide) (by decide), ite_eq_left ⟨rfl, rfl⟩]
  obtain ⟨B', eB, z1, z2, z3, z4⟩ := hB'
  rw [eB]
  -- what the block leaves
  have hX' : ∃ X', (if (c ||| o ||| l ||| k != 0) = true then leave X F c o l k else X) = X' ∧ X'.size ≤ X.size + 144 ∧ X.size ≤ X'.size ∧ (∀ b n, b + n ≤ X.size → Copied X' b X b n) ∧
      ((c ||| o ||| l ||| k != 0) = true → WfX X' X.size.toUInt32 ∧ ∀ vm, Holds p c o l k F vm → InX p.cfg X' X.size.toUInt32 vm) := by
    refine ⟨_, rfl, ?_⟩
    split
    · obtain ⟨y1, y2, y3, y4, y5⟩ := leave_ok X F c o l k hC.wf (by have := hB.xsize; omega)
      exact ⟨y1, y2, y3, fun _ => ⟨y4, fun vm => y5 _ vm⟩⟩
    · rename_i hn
      exact ⟨by omega, Nat.le_refl _, fun _ _ _ _ _ => rfl, fun h => absurd h hn⟩
  obtain ⟨X', eX, y1, y2, y3, y4⟩ := hX'
  rw [eX]
  have hx48 : wordOf B0 b.toNat 28 &&& 48 = 0 := by
    have := congrArg (· &&& (48 : UInt32)) hx0
    simp only [UInt32.and_assoc] at this
    rw [show (0xF0 : UInt32) &&& 48 = 48 from rfl] at this; simpa using this
  have walkedB : Walked1 B' b.toNat := by
    unfold Walked1
    rcases z4 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h]
    · rw [and_or_self _ _ _ (by decide)]; decide
    · rw [and_or_self _ _ _ (by decide)]; decide
  have leftOld : ∀ a < nb, a ≠ b.toNat → (Left B' a ↔ Left B a) ∧ recW B' a = recW B a := fun a ha hne => by
    unfold Left recW; rw [z2 a ha 28 (by decide) (by decide) hne, z2 a ha 16 (by decide) (by decide) hne]; exact ⟨.rfl, rfl⟩
  have notLeft : ¬ Left B b.toNat := fun h => hC.new h.walked
  have leftKeep : ∀ a < nb, Left B a → Left B' a ∧ recW B' a = recW B a := fun a ha hl => by
    have hne : a ≠ b.toNat := fun e => notLeft (e ▸ hl)
    exact ⟨(leftOld a ha hne).1.mpr hl, (leftOld a ha hne).2⟩
  refine ⟨r3.trans hB.ssize, by have := hB.xsize; omega, z1, fun a ha j h1 h2 h3 => ?_, fun a ha hw => ?_, fun a ha => ?_, fun q hq => ?_, hB.inner, fun a ha hl => ?_, fun t ht => ?_, fun a ha hw _ q h1 h2 => ?_⟩
  · by_cases hab : a = b.toNat
    · subst hab; rw [z3 j h1 h2 h3]; exact hB.words _ ha j h1 h2 h3
    · rw [z2 a ha j h1 (by omega) hab]; exact hB.words a ha j h1 h2 h3
  · have hne : a ≠ b.toNat := fun e => hw (e ▸ walkedB)
    have e28 := z2 a ha 28 (by decide) (by decide) hne
    rw [e28]; refine hB.keep a ha fun h => hw ?_
    unfold Walked1 at h ⊢; rw [e28]; exact h
  · by_cases hab : a = b.toNat
    · subst hab
      rcases z4 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h, or_and_mask _ _ _ (by decide), hx]
    · rw [z2 a ha 28 (by decide) (by decide) hab]; exact hB.flags a ha
  · obtain ⟨op', h1, h2⟩ := hB.slot q hq
    by_cases hj : ∃ j, j < seen T ∧ slotAt T j = q
    · obtain ⟨j, hj, hjq⟩ := hj
      obtain ⟨ws, delta, g1, g2, g3⟩ := r5 j hj
      obtain ⟨op2, a1, a2⟩ := hC.acc j hj
      rw [hjq] at g3 a1
      have : op2 = op' := code_inj (access_wf a2) h2.wf (a1.symm.trans h1)
      subst this
      obtain ⟨op3, b1, b2⟩ := h2.window a2 g1 g2
      exact ⟨op3, by rw [g3, h1]; exact b1, b2⟩
    · exact ⟨op', by rw [r4 q fun j hj' hjq => hj ⟨j, hj', hjq⟩]; exact h1, h2⟩
  · by_cases hab : a = b.toNat
    · subst hab
      have hs : (c ||| o ||| l ||| k != 0) = true := by
        rcases z4 with ⟨h, _, _⟩ | ⟨_, h⟩
        · exact h
        · exfalso
          have hl : wordOf B' b.toNat 28 &&& 48 = 48 := hl
          rw [h, hx] at hl
          have : (wordOf B0 b.toNat 28 ||| 16) &&& 32 = 0 := by
            rw [or_and_mask _ _ _ (by decide)]
            have := congrArg (· &&& (32 : UInt32)) hx48
            simp only [UInt32.and_assoc] at this
            rw [show (48 : UInt32) &&& 32 = 32 from rfl] at this; simpa using this
          have h2 := congrArg (· &&& (32 : UInt32)) hl
          simp only [UInt32.and_assoc] at h2
          rw [show (48 : UInt32) &&& 32 = 32 from rfl, this] at h2
          exact absurd h2 (by decide)
      have hr : recW B' b.toNat = X.size.toUInt32 := by
        rcases z4 with ⟨_, h, _⟩ | ⟨h, _⟩
        · exact h
        · rw [hs] at h; cases h
      obtain ⟨w1, w2⟩ := y4 hs
      rw [hr]
      refine ⟨w1, fun q hq t hedge hend => ?_⟩
      exact (hC.arrive (by omega) q hq t hedge (hend.imp (fun h => by omega) fun h => ⟨by omega, h.2⟩)).mono (fun _ h => h) w2
    · have hl' := (leftOld a ha hab).1.mp hl
      obtain ⟨w, f⟩ := hB.left a ha hl'
      obtain ⟨w1, w2⟩ := w.kept y2 y3
      rw [(leftOld a ha hab).2]
      exact ⟨w1, fun q hq t hedge hend => (f q hq t hedge hend).mono (fun _ h => h) fun vm => (w2 _ vm).mp⟩
  · exact (hB.enter t ht).imp_right fun h => h.on E ht (fun a ha hl => (hB.left a ha hl).1) y2 y3 leftKeep
  · have hne : a ≠ b.toNat := fun e => hw (e ▸ walkedB)
    have hw' : ¬ Walked1 B a := fun h => hw (by unfold Walked1 at h ⊢; rw [z2 a ha 28 (by decide) (by decide) hne]; exact h)
    obtain ⟨f1, f2⟩ := hB.fresh a ha hw' hne q h1 h2
    refine ⟨f1, (r4 q fun j hj hjq => ?_).trans f2⟩
    have := hC.runs.slot j hj
    exact hne (E.blocks.unique ha hC.lt ⟨h1, h2⟩ (by rw [← he]; omega))

/-! ## The start of a block -/

/-- What `entry` allows. -/
theorem entry_ok {G : Nat → VmState → Prop} {cur i : Nat} {s X B : ByteArray} {b : UInt32} (hb : b.toNat < nb) (hB : Base p B0 nb C G cur i s X B) (hw : ¬ Walked1 B b.toNat) :
    entry C B b (fld B b 28) = 0 ∨
    (degree B0 b.toNat ≠ 3 ∧ ¬ (C.callx = true ∧ wordOf B0 b.toNat 28 &&& 4 ≠ 0) ∧ Left B (wordOf B0 b.toNat 20).toNat ∧ fld B b 20 = wordOf B0 b.toNat 20 ∧
      ((entry C B b (fld B b 28) = 1 ∧ degree B0 b.toNat = 1) ∨ (entry C B b (fld B b 28) = 2 ∧ degree B0 b.toNat = 2 ∧ Left B (wordOf B0 b.toNat 24).toNat ∧ fld B b 24 = wordOf B0 b.toNat 24))) := by
  have hnb := E.nb_small
  have w28 : fld B b 28 = wordOf B0 b.toNat 28 := (fld_word B (by omega) (by decide)).trans (hB.keep _ hb hw)
  have w20 : fld B b 20 = wordOf B0 b.toNat 20 := (fld_word B (by omega) (by decide)).trans (hB.words _ hb 20 (by decide) (by decide) (by decide))
  have w24 : fld B b 24 = wordOf B0 b.toNat 24 := (fld_word B (by omega) (by decide)).trans (hB.words _ hb 24 (by decide) (by decide) (by decide))
  have fr := E.blocks.from_ _ hb
  rw [w28]
  unfold entry; dsimp only
  rw [w20, w24]
  by_cases hc : (C.callx && wordOf B0 b.toNat 28 &&& 4 != 0) = true
  · exact .inl (ite_eq_left hc)
  · rw [ite_eq_right hc]
    have hc' : ¬ (C.callx = true ∧ wordOf B0 b.toNat 28 &&& 4 ≠ 0) := fun h => hc (by simp [h.1, h.2])
    have left_of : ∀ a : UInt32, a.toNat < nb → (fld B a 28 &&& 48 == 48) = true → Left B a.toNat := fun a ha h => by
      rw [fld_word B (by omega) (by decide)] at h; exact eq_of_beq h
    by_cases h1 : (wordOf B0 b.toNat 28 &&& 3 == 1) = true
    · rw [ite_eq_left h1]
      have d1 : degree B0 b.toNat = 1 := eq_of_beq h1
      have hd : degree B0 b.toNat ≠ 3 := by rw [d1]; decide
      split
      · rename_i h; exact .inr ⟨hd, hc', left_of _ ((fr hd).1 (by rw [d1]; decide)) h, rfl, .inl ⟨rfl, d1⟩⟩
      · exact .inl rfl
    · rw [ite_eq_right h1]
      by_cases h2 : (wordOf B0 b.toNat 28 &&& 3 == 2) = true
      · rw [ite_eq_left h2]
        have d2 : degree B0 b.toNat = 2 := eq_of_beq h2
        have hd : degree B0 b.toNat ≠ 3 := by rw [d2]; decide
        split
        · rename_i h
          obtain ⟨ha, hb'⟩ := (Bool.and_eq_true _ _).mp h
          exact .inr ⟨hd, hc', left_of _ ((fr hd).1 (by rw [d2]; decide)) ha, rfl, .inr ⟨rfl, d2, left_of _ ((fr hd).2 d2) hb', rfl⟩⟩
        · exact .inl rfl
      · rw [ite_eq_right h2]; exact .inl rfl

/-- **All blocks from place `i` of the order on.** -/
theorem blocks_walk : ∀ (m : Nat) {G : Nat → VmState → Prop} {i : UInt32} {s F X T B : ByteArray}, nb - i.toNat = m → i.toNat ≤ nb → Base p B0 nb C G nb (i.toNat + 1) s X B → 144 ≤ F.size → (∀ n, Runs T 0 n n) → seen T = 0 →
    ∃ G' j X', Base p B0 nb C G' nb j (Next C i s F X T B).s X' (Next C i s F X T B).B := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G i s F X T B hm hle hB hF hT hT0
    have hnb := E.nb_small
    have hCnb := E.ctx.nb
    by_cases hi : i < C.nb
    · have hi' := UInt32.lt_iff_toNat_lt.mp hi
      rw [hCnb] at hi'
      have e1 : (i + 1).toNat = i.toNat + 1 := at_add (by show _ + 1 < _; omega)
      have next : ∀ {G : Nat → VmState → Prop} {s F X T B : ByteArray}, Base p B0 nb C G nb (i.toNat + 1 + 1) s X B → 144 ≤ F.size → (∀ n, Runs T 0 n n) → seen T = 0 →
          ∃ G' j X', Base p B0 nb C G' nb j (Next C (i + 1) s F X T B).s X' (Next C (i + 1) s F X T B).B := fun h1 h2 h3 h4 =>
        ih (nb - (i + 1).toNat) (by omega) rfl (by omega) (by rw [e1]; exact h1) h2 h3 h4
      have more : ∀ {cur j j' : Nat} {G s X B}, j ≤ j' → Base p B0 nb C G cur j s X B → Base p B0 nb C G cur j' s X B := fun hj h =>
        ⟨h.ssize, Nat.le_trans h.xsize (Nat.mul_le_mul_left _ hj), h.bsize, h.words, h.keep, h.flags, h.slot, h.inner, h.left, h.enter, h.fresh⟩
      -- a block that is opened is walked, closed, and followed by the next
      have opened : ∀ (b e pc : UInt32) (c o l k : UInt64) (F1 : ByteArray), Cur p B0 nb C G b.toNat pc e c o l k 0 s F1 X T B → 
          ∃ G' j X', Base p B0 nb C G' nb j (forward C (i + 1) b pc e c o l k 0 s F1 X T B).s X' (forward C (i + 1) b pc e c o l k 0 s F1 X T B).B := fun b e pc c o l k F1 hC => by
        have hB1 : Base p B0 nb C G b.toNat (i + 1).toNat s X B := by
          rw [e1]
          exact ⟨hB.ssize, hB.xsize, hB.bsize, hB.words, hB.keep, hB.flags, hB.slot, hB.inner, hB.left, hB.enter, fun a ha hw _ => hB.fresh a ha hw (by omega)⟩
        obtain ⟨G2, c2, o2, l2, k2, live2, s2, F2, T2, eq2, hB2, hC2⟩ := slots_walk E _ rfl hB1 hC
        obtain ⟨s3, X3, T3, B3, eq3, hB3, hT3, hT03⟩ := block_end E (by omega) hB2 hC2
        rw [eq2, eq3]
        exact next (by rw [e1] at hB3; exact hB3) hC2.wf.size hT3 hT03
      have eN : Next C i s F X T B = Next C i s F X T B := rfl
      conv at eN => rhs; unfold Next
      rw [ite_eq_left hi] at eN
      extract_lets +onlyGivenNames b w at eN
      by_cases hb : (decide (b < C.nb) && w &&& 16 == 0) = true
      · rw [ite_eq_left hb] at eN
        obtain ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hb
        have hbn : b.toNat < nb := by rw [← hCnb]; exact UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hb1)
        have hb26 : b.toNat < 2 ^ 26 := by omega
        have hw : ¬ Walked1 B b.toNat := fun h => h (by have h2 := eq_of_beq hb2; rwa [show w = wordOf B b.toNat 28 from fld_word B (k := 28) hb26 (by decide)] at h2)
        have epc : (fld B b 0).toNat = first B0 b.toNat := by rw [fld_word B hb26 (by decide)]; exact congrArg UInt32.toNat (hB.words _ hbn 0 (by decide) (by decide) (by decide))
        have een : (fld B b 4).toNat = stop B0 b.toNat := by rw [fld_word B hb26 (by decide)]; exact congrArg UInt32.toNat (hB.words _ hbn 4 (by decide) (by decide) (by decide))
        have hlt := E.blocks.lt _ hbn
        -- the cursor in front of the first slot
        have cur : ∀ (c o l k : UInt64) (F1 : ByteArray), WfF c o l k F1 → ((∀ vm, Holds p c o l k F1 vm) ∨ Entered p B0 C X B b.toNat (Holds p c o l k F1)) →
            Cur p B0 nb C G b.toNat (fld B b 0) (fld B b 4) c o l k 0 s F1 X T B := fun c o l k F1 hwf hst =>
          ⟨hbn, hw, een, Nat.le_of_eq epc.symm, UInt32.le_iff_toNat_le.mpr (by omega), hwf, epc ▸ hT _, fun j hj => by omega, fun q h1 h2 => hB.fresh _ hbn hw (by omega) q (by omega) h2, fun _ => hst, fun h => by omega⟩
        extract_lets +onlyGivenNames how at eN
        have hen := entry_ok E hbn hB hw
        change how = 0 ∨ (_ ∧ _ ∧ _ ∧ _ ∧ ((how = 1 ∧ _) ∨ (how = 2 ∧ _))) at hen
        rcases hen with h0 | ⟨hd, hlead, hl1, f20, hor⟩
        · rw [ite_eq_left (by rw [h0]; rfl)] at eN
          rw [eN]
          exact opened _ _ _ _ _ _ _ _ (cur 0 0 0 0 F ⟨hF, ⟨.zero, .zero, .zero, .zero⟩⟩ (.inl Holds.none))
        · have hne : ¬ (how == 0) = true := by rcases hor with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
          rw [ite_eq_right hne] at eN
          have fr := E.blocks.from_ _ hbn hd
          have rec1 : ∀ x : UInt32, x.toNat < nb → recOf B x = recW B x.toNat := fun x hx => fld_word B (by omega) (by decide)
          extract_lets p1 F1 at eN
          rw [eN]
          rcases hor with ⟨h1, d1⟩ | ⟨h2, d2, hl2, f24⟩
          · have n1 := fr.1 (by rw [d1]; decide)
            have eF : F1 = carry F X (recW B (wordOf B0 b.toNat 20).toNat) := (ite_eq_left (by rw [h1]; rfl)).trans (by rw [← rec1 _ n1, ← f20])
            obtain ⟨g1, g2, g3⟩ := carry_ok F X _ hF (hB.left _ n1 hl1).1
            rw [eF]
            exact opened _ _ _ _ _ _ _ _ (cur _ _ _ _ _ g2 (.inr ⟨hd, hlead, fun _ => ⟨hl1, fun vm => g3 _ vm⟩, fun h => by rw [d1] at h; exact absurd h (by decide)⟩))
          · have n1 := fr.1 (by rw [d2]; decide)
            have n2 := fr.2 d2
            have eF : F1 = join F X (recW B (wordOf B0 b.toNat 20).toNat) (recW B (wordOf B0 b.toNat 24).toNat) := (ite_eq_right (by rw [h2]; decide)).trans (by rw [← rec1 _ n1, ← rec1 _ n2, ← f20, ← f24])
            obtain ⟨⟨g1, g2, g3⟩, ⟨_, _, g4⟩⟩ := join_ok F X _ _ hF (hB.left _ n1 hl1).1 (hB.left _ n2 hl2).1
            rw [eF]
            exact opened _ _ _ _ _ _ _ _ (cur _ _ _ _ _ g2 (.inr ⟨hd, hlead, fun _ => ⟨hl1, fun vm => g3 _ vm⟩, fun _ => ⟨hl2, fun vm => g4 _ vm⟩⟩))
      · rw [ite_eq_right hb, idle_next C (i + 1) b 0 s F X T B hT0] at eN
        rw [eN]
        exact next (more (by omega) hB) hF hT hT0
    · refine ⟨G, i.toNat + 1, X, ?_⟩
      have eN : Next C i s F X T B = ⟨s, B⟩ := ite_eq_right hi
      rw [eN]; exact hB

/-! ## The two programs -/

theorem Base.lockstep {G : Nat → VmState → Prop} {j : Nat} {s X B : ByteArray} (hB : Base p B0 nb C G nb j s X B) : Lockstep (withSlots p s) p G ∧
    (∀ q < p.numSlots, ∃ op', (withSlots p s).getSlotRaw q = op'.encodeSlot ∧ (withSlots p s).getSlot q = op' ∧ Became p (G q) op' (p.getSlot q)) := by
  have hhdr : ProgHeaderEq (withSlots p s) p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB.ssize⟩
  have hsz : s.size = 16 * p.numSlots := hB.ssize.trans E.plain.slots
  have slots : ∀ q < p.numSlots, ∃ op', (withSlots p s).getSlotRaw q = op'.encodeSlot ∧ (withSlots p s).getSlot q = op' ∧ Became p (G q) op' (p.getSlot q) := fun q hq => by
    obtain ⟨op', h1, h2⟩ := hB.slot q hq
    have hr : (withSlots p s).getSlotRaw q = op'.encodeSlot := by
      rw [PackedIrProg.getSlotRaw_eq_fast]
      unfold PackedIrProg.getSlotRawFast; dsimp only
      rw [ite_eq_left (by omega)]; exact h1
    refine ⟨op', hr, ?_, h2⟩
    unfold PackedIrProg.getSlot; rw [hr]; exact IrOpView.decodeSlot_encodeSlot _ h2.wf
  have hemp : ∀ q, ((withSlots p s).getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
    by_cases hq : q < p.numSlots
    · obtain ⟨op', _, h1, h2⟩ := slots q hq
      obtain ⟨mid, r1, ⟨a, b, c, k1, k2, k3, k4⟩, _⟩ := h2.rel
      rw [h1, FusedPipeline.fusedFrameWinSlotRel_emp r1]
      have e4 : (mid == .empty) = (c == .empty) := by cases k4 <;> rfl
      have e3 : (c == .empty) = (b == .empty) := by cases k3 <;> rfl
      have e2 : (b == .empty) = (a == .empty) := by cases k2 <;> rfl
      have e1 : (a == .empty) = (p.getSlot q == .empty) := by generalize p.getSlot q = op at k1 ⊢; cases k1 <;> rfl
      rw [e4, e3, e2, e1]
    · have : (withSlots p s).getSlot q = p.getSlot q := by
        unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by rw [E.plain.slots]; omega)]
      rw [this]
  -- a block that something other than a branch leads to starts with nothing known
  have bare : ∀ t < nb, ¬ Free p (first B0 t) → ∀ vm, G (first B0 t) vm := fun t ht hf =>
    (hB.enter t ht).elim id fun h => absurd (E.blocks.into t ht h.deg).1 hf
  refine ⟨⟨hhdr, hemp, ?_, ?_, ?_, ?_, ?_, ?_⟩, slots⟩
  · obtain ⟨t, ht, e⟩ := E.blocks.entry
    rw [← e]; exact bare t ht fun h => h.entry e
  · intro q hq hq1 hr
    obtain ⟨t, ht, e⟩ := E.blocks.leaves q hq1 (.inr hr)
    rw [← e]; exact bare t ht fun h => h.behind q e.symm hr
  · intro q hq c hc hlt hne
    obtain ⟨t, ht, e⟩ := E.blocks.callee q hq c hc hlt hne
    rw [← e]; exact bare t ht fun h => h.callee (by rw [e]; exact hne) q hq c hc e.symm
  · intro hx t ht hl
    obtain ⟨a, ha, e⟩ := E.blocks.lead t ht hl
    rw [← e] at hl ⊢
    exact (hB.enter a ha).elim id fun h => absurd ⟨E.ctx.callx hx, E.blocks.pub a ha hl⟩ h.lead
  · intro q hq sys st hr hcu hpc hval hG
    obtain ⟨op', _, h1, h2⟩ := slots q hq
    obtain ⟨mid, r1, r2, r3⟩ := h2.rel
    rw [h1]
    refine Eq.trans ?_ (r3 sys st hr hcu hG)
    refine stepOpView_fusedFrameWinRel (withSlots p s) p sys op' mid st hhdr hemp ?_ hval r1
    rintro ⟨_, _, _, _, _, _, _, _, _, _, hm⟩
    subst hm
    obtain ⟨a, b, c, k1, k2, k3, k4⟩ := r2
    have h0 := E.early hq
    cases k4; cases k3; cases k2
    generalize p.getSlot q = op at k1 h0
    cases k1; exact h0.elim
  · intro q hq hnc sys st st' hr hcu hpc hcold hG hedge hlt hs
    by_cases hst : IsStart B0 nb st'.vm.pc
    · obtain ⟨t, ht, e⟩ := hst
      rw [← e] at hedge ⊢
      rcases hB.enter t ht with h | h
      · exact h _
      · obtain ⟨a, ha, hend, hor⟩ := (E.blocks.into t ht h.deg).2 q hq hedge
        rcases hor with ⟨e1, hd⟩ | ⟨e1, hd⟩
        · obtain ⟨g1, g2⟩ := h.first hd
          rw [← e1] at g1 g2
          exact g2 _ ((hB.left _ ha g1).2 q hq _ hedge hend sys st st' hr hcu hG hs)
        · obtain ⟨g1, g2⟩ := h.second hd
          rw [← e1] at g1 g2
          exact g2 _ ((hB.left _ ha g1).2 q hq _ hedge hend sys st st' hr hcu hG hs)
    · exact hB.inner q hq _ hlt hedge hst sys st st' hr hcu hG hs

end

end Trjitt.Ir.FlatOptimizer.Fwd

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Fwd

/-- **Part B.** The program after `forward` runs as the one before, and its slots are rewritten in ways the later parts know. -/
theorem forward_ok (p : PackedIrProg) (h : Plain 19 p) (hsm : p.numSlots < 2 ^ 24) (B : ByteArray) (nb : UInt32) (hb : Blocks p B nb.toNat) (hw : Clear B nb.toNat 0xF0) (C : Ctx) (hc : CtxOf p nb.toNat C)
    (X : ByteArray) (hX : X.size = 0) :
    let r := forward C 0 0 0 0 0 0 0 0 0 p.slots (fresh 144 5) X .empty B
    Forwarded p r.s ∧ SameTable r.B B nb.toNat ∧ Clear r.B nb.toNat 0xC0 := by
  have E : Env0 p B nb.toNat C := ⟨h, hsm, hb, hw, hc⟩
  have notLeft : ∀ a < nb.toNat, ¬ Left B a := fun a ha hl => by
    have h1 := congrArg (· &&& (48 : UInt32)) (hw a ha)
    simp only [UInt32.and_assoc] at h1
    rw [show (0xF0 : UInt32) &&& 48 = 48 from rfl, show wordOf B a 28 &&& 48 = 48 from hl] at h1
    exact absurd h1 (by decide)
  have base : Base p B nb.toNat C (fun _ _ => True) nb.toNat ((0 : UInt32).toNat + 1) p.slots X B := by
    refine ⟨rfl, by omega, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun q hq => ⟨_, E.raw hq, .refl (E.early hq) (h.at_ q hq).small⟩, fun _ _ _ _ _ _ => .true _ _ _ _ fun _ => trivial,
      fun a ha hl => absurd hl (notLeft a ha), fun _ _ => .inl fun _ => trivial, fun _ _ _ _ _ _ _ => ⟨fun _ => trivial, rfl⟩⟩
  have hT0 : seen ByteArray.empty = 0 := by unfold seen; rw [Runs.zero rfl]; rfl
  have hR0 : runs ByteArray.empty = 0 := by unfold runs; rw [Runs.zero rfl]; rfl
  have hT : ∀ n, Runs ByteArray.empty 0 n n := fun n =>
    ⟨.inl rfl, by rw [hT0, hR0]; exact Nat.le_refl _, by omega, fun b _ h => absurd (by simp) h, fun j hj => by omega, fun j hj => by omega, fun i j _ hj => by omega⟩
  intro r
  obtain ⟨G, j, X', hB⟩ := blocks_walk E _ (i := 0) (F := fresh 144 5) rfl (Nat.zero_le _) base (by unfold fresh; rw [zeroByteArray_size]; decide) hT hT0
  rw [← idle_next C 0 0 0 p.slots (fresh 144 5) X .empty B hT0] at hB
  change Base p B nb.toNat C G nb.toNat j r.s X' r.B at hB
  obtain ⟨lock, slots⟩ := hB.lockstep E
  refine ⟨⟨hB.ssize, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun sys hsys fuel vm he => lock.sound sys hsys fuel vm he⟩, ⟨hB.bsize, fun b hb' => ⟨hB.words b hb' 0 (by decide) (by decide) (by decide), hB.words b hb' 4 (by decide) (by decide) (by decide)⟩, fun b hb' => ?_⟩, fun b hb' => ?_⟩
  · obtain ⟨op', _, h1, h2⟩ := slots q hq
    obtain ⟨mid, r1, r2, _⟩ := h2.rel
    exact ⟨mid, h1 ▸ r1, r2⟩
  · obtain ⟨op', h0, h1, h2⟩ := slots q hq
    exact ⟨by rw [h1, h0], by rw [h0]; exact h2.small⟩
  · obtain ⟨op', _, h1, h2⟩ := slots q hq
    rw [h1]; exact h2.frame
  · have := congrArg (· &&& (0xFFFF0007 : UInt32)) (hB.flags b hb')
    simp only [UInt32.and_assoc] at this
    rw [show (0xFFFFFFCF : UInt32) &&& 0xFFFF0007 = 0xFFFF0007 from rfl] at this; exact this
  · have h1 := congrArg (· &&& (0xC0 : UInt32)) (hB.flags b hb')
    simp only [UInt32.and_assoc] at h1
    rw [show (0xFFFFFFCF : UInt32) &&& 0xC0 = 0xC0 from rfl] at h1
    have h2 := congrArg (· &&& (0xC0 : UInt32)) (hw b hb')
    simp only [UInt32.and_assoc] at h2
    rw [show (0xF0 : UInt32) &&& 0xC0 = 0xC0 from rfl] at h2
    rw [h1, h2]; rfl

#trjitt_verify_axioms forward_ok

end Trjitt.Ir.FlatOptimizer
