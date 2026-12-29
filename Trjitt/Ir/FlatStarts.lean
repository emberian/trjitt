-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatRead

/-!
# Where blocks start: a program whose slots are its text's

One round of `starts` reads one operation. It gives up at a slot that no frontend writes there.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides)

/-- Why `starts` marks a slot for a block, and for an indirect call. -/
def WhyV (p : PackedIrProg) (q : Nat) : Prop :=
  p.getSlot q ≠ .empty ∨ (∃ a, a + 1 = q ∧ (p.getSlot a).isBlockTerminator = true) ∨ ∃ a < p.numSlots, (p.getSlot a).isBlockTerminator = true ∧ HasFlowEdge p a q
def WhyU (p : PackedIrProg) (q : Nat) : Prop :=
  p.getSlot q ≠ .empty ∨ (∃ a, a + 1 = q ∧ ((p.getSlot a).isCall = true ∨ p.getSlot a = .exit)) ∨ ∃ a < p.numSlots, (p.getSlot a).isBlockTerminator = true ∧ HasFlowEdge p a q

structure Begun (p : PackedIrProg) (S S' k : Nat) (fl : UInt32) (v u : ByteArray) : Prop where
  read   : Read p (fun _ => False) k fl v
  sizeV  : v.size = S
  sizeU  : u.size = S'
  behind : ∀ q < k, q + 1 < p.numSlots → (p.getSlot q).isCall = true → tst u (q + 1) = true
  headV  : ∀ q < p.numSlots, tst v q = true → WhyV p q
  headU  : ∀ q < p.numSlots, tst u q = true → WhyU p q

theorem tst_two {v : ByteArray} {a b : UInt32} {q : Nat} (h : tst (setBit (setBit v a) b) q = true) : tst v q = true ∨ q = a.toNat ∨ q = b.toNat := by
  rcases tst_setBit_or _ _ _ h with h | h
  · exact (tst_setBit_or _ _ _ h).imp_right .inl
  · exact .inr (.inr h)

/-- One more slot, for both sets. -/
theorem Begun.next {p : PackedIrProg} {S S' k : Nat} {fl fl' : UInt32} {v u v' u' : ByteArray} (h : Begun p S S' k fl v u) (hk : k < p.numSlots)
    (r : Read p (fun _ => False) (k + 1) fl' v') (hv : v'.size = v.size) (hu : u'.size = u.size) (up : ∀ q, tst u q = true → tst u' q = true)
    (hb : k + 1 < p.numSlots → (p.getSlot k).isCall = true → tst u' (k + 1) = true)
    (nv : ∀ q < p.numSlots, tst v' q = true → tst v q = true ∨ WhyV p q) (nu : ∀ q < p.numSlots, tst u' q = true → tst u q = true ∨ WhyU p q) : Begun p S S' (k + 1) fl' v' u' :=
  ⟨r, hv.trans h.sizeV, hu.trans h.sizeU, fun q hq a b => by
    by_cases e : q = k
    · subst e; exact hb a b
    · exact up _ (h.behind q (by omega) a b), fun q hq t => (nv q hq t).elim (h.headV q hq) id, fun q hq t => (nu q hq t).elim (h.headU q hq) id⟩

theorem stride_one {op : IrOpView} (h : (tagNo op).toUInt32 ≤ 19) (hw : ∀ d w, op ≠ .lddw d w) : op.slotStride = 1 := by
  cases op with
  | lddw d w => exact absurd rfl (hw d w)
  | fusedCmpBranch => exact absurd h (show ¬ (28 : UInt8).toUInt32 ≤ 19 by decide)
  | macroOp => exact absurd h (show ¬ (29 : UInt8).toUInt32 ≤ 19 by decide)
  | _ => rfl

section
variable {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) {S S' : Nat} (hS : p.numSlots ≤ 8 * S) (hS' : p.numSlots ≤ 8 * S')
include h hp hS hS'

theorem starts_step (tv : UInt64) {pc fl : UInt32} {v u : ByteArray} (hk : pc.toNat < p.numSlots) (st : Begun p S S' pc.toNat fl v u) :
    (∃ v' u', starts p.slots tv p.numSlots.toUInt32 pc fl v u = ⟨v', u', 4⟩ ∧ (p.getSlot pc.toNat = .empty ∨ 18 < (tagOf (p.getSlotRaw pc.toNat).1).toNat ∨
      ∃ d w, p.getSlot pc.toNat = .lddw d w ∧ ¬ (pc.toNat + 1 < p.numSlots ∧ p.getSlot (pc.toNat + 1) = .empty))) ∨
    ∃ pc' fl' v' u', starts p.slots tv p.numSlots.toUInt32 pc fl v u = starts p.slots tv p.numSlots.toUInt32 pc' fl' v' u' ∧ pc'.toNat = pc.toNat + (p.getSlot pc.toNat).slotStride ∧
      Begun p S S' pc'.toNat fl' v' u' := by
  have hl := h.lt
  have hN := num_nat h
  have e1 := succ_nat (x := pc) (by omega)
  have sh := shape (q := pc.toNat) (by omega) (hp _ hk)
  have eu : pc.toNat.toUInt32 = pc := u32_ofNat
  have R := st.read
  have upv := fun a q => tst_setBit_mono v a q
  have upu := fun a q => tst_setBit_mono u a q
  have rv : ∀ (a : UInt32), a.toNat < p.numSlots → a.toNat / 8 < v.size := fun a ha => by rw [st.sizeV]; omega
  have ru : ∀ (a : UInt32), a.toNat < p.numSlots → a.toNat / 8 < u.size := fun a ha => by rw [st.sizeU]; omega
  rw [starts, ite_eq_left ((num_lt h).mpr hk)]; dsimp only
  rw [lo_eq h hk, hi_eq h hk]
  -- the slots that the walk looks at besides
  have zero : ∀ a : UInt32, a.toNat < p.numSlots → (tagOf (r64 p.slots (ShiftLeft.shiftLeft a (4 : UInt32))) = 0 ↔ p.getSlot a.toNat = .empty) := fun a ha => by rw [lo_eq h ha]; exact tag_zero (hp _ ha)
  have h256 : (tagOf (p.getSlotRaw pc.toNat).1).toNat < 256 := by rw [tag_nat]; exact UInt8.toNat_lt _
  have str : tagOf (p.getSlotRaw pc.toNat).1 ≤ 19 → (∀ d w, p.getSlot pc.toNat ≠ .lddw d w) → (pc + 1).toNat = pc.toNat + (p.getSlot pc.toNat).slotStride := fun a b => by
    rw [stride_one ((hp _ hk).tag ▸ a) b]; exact e1
  have rn : ∀ fl', tagOf (p.getSlotRaw pc.toNat).1 ≤ 19 → Flags p (pc.toNat + 1) fl' → (∀ d w, p.getSlot pc.toNat = .lddw d w → pc.toNat + 1 < p.numSlots ∧ p.getSlot (pc.toNat + 1) = .empty) →
      (p.getSlot pc.toNat).isBlockTerminator = false → (p.getSlot pc.toNat).isCall = false → Begun p S S' (pc.toNat + 1) fl' v u := fun fl' a b c d e =>
    st.next hk (R.next hk rfl (fun _ a => a) b a c (fun _ k => by rw [d] at k; exact k.elim nofun False.elim) (fun _ _ k => by rw [d] at k; cases k) (fun _ k => by rw [k] at e; cases e)) rfl rfl (fun _ a => a)
      (fun _ k => by rw [e] at k; cases k) (fun _ _ a => .inl a) fun _ _ a => .inl a
  -- a branch: its target `T`
  have br : ∀ T : UInt32, (p.getSlot pc.toNat).isBlockTerminator = true → (p.getSlot pc.toNat).isCall = false → tagOf (p.getSlotRaw pc.toNat).1 ≤ 19 →
      (∀ t, HasFlowEdge p pc.toNat t → t = T.toNat ∨ t = pc.toNat + 1) → HasFlowEdge p pc.toNat T.toNat → ∀ c : Bool,
      Begun p S S' (pc.toNat + 1) fl (setBit (setBit v (pc + 1)) T) (if c then setBit u T else u) := fun T bt c ht f f' cc => by
    have hu : (if cc then setBit u T else u).size = u.size := by cases cc <;> simp
    refine st.next hk (R.next hk (by rw [size_setBit, size_setBit]) (fun q a => tst_setBit_mono _ _ _ (upv _ q a)) (R.flags.same (fun _ k => by rw [k] at c; cases c) fun _ k => by rw [k] at c; cases c) ht
      (fun d w k => by rw [k] at bt; cases bt) (fun a _ => tst_setBit_mono _ _ _ (e1 ▸ tst_setBit_self v (pc + 1) (rv _ (by omega)))) (fun t ht _ k => ?_) fun _ k => by rw [k] at c; cases c)
      (by rw [size_setBit, size_setBit]) hu (fun q a => ?_) (fun _ k => by rw [k] at c; cases c) (fun q _ a => ?_) fun q _ a => ?_
    · rcases f t k with k | k
      · rw [k]; exact tst_setBit_self _ _ (by rw [size_setBit]; exact rv _ (by omega))
      · rw [k]; exact tst_setBit_mono _ _ _ (e1 ▸ tst_setBit_self v (pc + 1) (rv _ (by omega)))
    · cases cc
      · exact a
      · exact upu _ q a
    · rcases tst_two a with a | a | a
      · exact .inl a
      · exact .inr (.inr (.inl ⟨pc.toNat, by omega, bt⟩))
      · exact .inr (.inr (.inr ⟨pc.toNat, hk, bt, a ▸ f'⟩))
    · cases cc
      · exact .inl a
      · exact (tst_setBit_or _ _ _ a).imp_right fun (a : q = T.toNat) => .inr (.inr ⟨pc.toNat, hk, bt, a ▸ f'⟩)
  -- a call or a return: it ends its block, and the slot behind it is an entry
  have ca : ∀ fl', (p.getSlot pc.toNat).isCall = true ∨ p.getSlot pc.toNat = .exit → tagOf (p.getSlotRaw pc.toNat).1 ≤ 19 → Flags p (pc.toNat + 1) fl' → (∀ t, ¬ HasFlowEdge p pc.toNat t) →
      ∀ v' u' : ByteArray, v'.size = v.size → u'.size = u.size → (∀ q, tst (setBit v (pc + 1)) q = true → tst v' q = true) → (∀ q, tst (setBit u (pc + 1)) q = true → tst u' q = true) →
      (∀ q < p.numSlots, tst v' q = true → tst (setBit v (pc + 1)) q = true ∨ p.getSlot q ≠ .empty) → (∀ q < p.numSlots, tst u' q = true → tst (setBit u (pc + 1)) q = true ∨ p.getSlot q ≠ .empty) →
      (∀ c, p.getSlot pc.toNat = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → tst v' c.toNat = true) → Begun p S S' (pc.toNat + 1) fl' v' u' :=
    fun fl' o ht hf nof v' u' sv su mv mu bv bu hc => by
      have bt : (p.getSlot pc.toNat).isBlockTerminator = true := by
        rcases o with o | o
        · generalize p.getSlot pc.toNat = op at o; cases op <;> first | rfl | cases o
        · rw [o]; rfl
      refine st.next hk (R.next hk sv (fun q a => mv _ (upv _ q a)) hf ht (fun d w k => by rw [k] at bt; cases bt) (fun a _ => mv _ (e1 ▸ tst_setBit_self v (pc + 1) (rv _ (by omega))))
        (fun t _ _ k => absurd k (nof t)) hc) sv su (fun q a => mu _ (upu _ q a)) (fun a _ => mu _ (e1 ▸ tst_setBit_self u (pc + 1) (ru _ (by omega)))) (fun q hq a => ?_) fun q hq a => ?_
      · rcases bv q hq a with a | a
        · exact (tst_setBit_or _ _ _ a).imp_right fun a => .inr (.inl ⟨pc.toNat, by omega, bt⟩)
        · exact .inr (.inl a)
      · rcases bu q hq a with a | a
        · exact (tst_setBit_or _ _ _ a).imp_right fun a => .inr (.inl ⟨pc.toNat, by omega, o⟩)
        · exact .inr (.inl a)
  generalize tagOf (p.getSlotRaw pc.toNat).1 = tag at sh h256 str rn br ca ⊢
  cases sh with
  | cond hh bt c n f =>
    right; rw [eu] at f
    have hc : ¬ tag - 1 < 5 ∧ ¬ tag - 7 < 3 ∧ tag - 10 < 5 ∧ tag ≤ 19 := by rcases hh with rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_right hc.1, ite_eq_right hc.2.1, ite_eq_left hc.2.2.1]
    refine ⟨_, _, _, _, rfl, str hc.2.2.2 (fun d w k => by rw [k] at bt; cases bt), ?_⟩
    rw [e1]
    have := br _ bt c hc.2.2.2 (fun t => (f t).mp) ((f _).mpr (.inl rfl)) (decide ((offOf (p.getSlotRaw pc.toNat).1).toInt32 ≤ 0))
    simp only [decide_eq_true_eq] at this; exact this
  | jump hh bt c n f =>
    right; rw [eu] at f; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at bt; cases bt), ?_⟩
    rw [e1]
    have := br _ bt c (by decide) (fun t k => .inl ((f t).mp k)) ((f _).mpr rfl) (decide ((offOf (p.getSlotRaw pc.toNat).1).toInt32 ≤ 0))
    simp only [decide_eq_true_eq] at this; exact this
  | call hh c o e =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [e]
    have nof : ∀ t, ¬ HasFlowEdge p pc.toNat t := fun t => by unfold HasFlowEdge; rw [o]; exact id
    have same : ∀ {k : UInt32}, p.getSlot pc.toNat = .callImm k → k = c := fun k => by rw [o] at k; injection k with k; exact k.symm
    split
    · rename_i hh; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
      have hc := (num_lt h).mp hh.1
      have hz : p.getSlot c.toNat ≠ .empty := fun k => hh.2 ((zero c hc).mpr k)
      refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at o; cases o), ?_⟩
      rw [e1]
      refine ca _ (.inl (by rw [o]; rfl)) (by decide) (R.flags.imm o) nof _ _ (by rw [size_setBit, size_setBit]) (by rw [size_setBit, size_setBit]) (fun q a => tst_setBit_mono _ _ _ a) (fun q a => tst_setBit_mono _ _ _ a)
        (fun q _ a => (tst_setBit_or _ _ _ a).imp_right fun (a : q = c.toNat) => a ▸ hz) (fun q _ a => (tst_setBit_or _ _ _ a).imp_right fun (a : q = c.toNat) => a ▸ hz) fun k g _ _ => ?_
      rw [same g]; exact tst_setBit_self _ _ (by rw [size_setBit]; exact rv _ hc)
    · rename_i hh; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
      refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at o; cases o), ?_⟩
      rw [e1]
      refine ca _ (.inl (by rw [o]; rfl)) (by decide) (R.flags.imm o) nof _ _ (size_setBit _ _) (size_setBit _ _) (fun q a => a) (fun q a => a)
        (fun q _ a => .inl a) (fun q _ a => .inl a) fun k g a b => ?_
      rw [same g] at a b
      exact absurd ⟨(num_lt h).mpr a, fun k => b ((zero c a).mp k)⟩ hh
  | sys hh c o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at o; cases o), ?_⟩
    rw [e1]
    exact ca _ (.inl (by rw [o]; rfl)) (by decide) (R.flags.same (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun t => by unfold HasFlowEdge; rw [o]; exact id) _ _
      (size_setBit _ _) (size_setBit _ _) (fun q a => a) (fun q a => a) (fun q _ a => .inl a) (fun q _ a => .inl a) fun k g => by rw [o] at g; cases g
  | reg hh c o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at o; cases o), ?_⟩
    rw [e1]
    exact ca _ (.inl (by rw [o]; rfl)) (by decide) (R.flags.reg o) (fun t => by unfold HasFlowEdge; rw [o]; exact id) _ _
      (size_setBit _ _) (size_setBit _ _) (fun q a => a) (fun q a => a) (fun q _ a => .inl a) (fun q _ a => .inl a) fun k g => by rw [o] at g; cases g
  | exit hh o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    refine ⟨_, _, _, _, rfl, str (by decide) (fun d w k => by rw [k] at o; cases o), ?_⟩
    rw [e1]
    exact ca _ (.inr o) (by decide) (R.flags.same (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun t => by unfold HasFlowEdge; rw [o]; exact id) _ _
      (size_setBit _ _) (size_setBit _ _) (fun q a => a) (fun q a => a) (fun q _ a => .inl a) (fun q _ a => .inl a) fun k g => by rw [o] at g; cases g
  | wide hh d w o =>
    subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    split
    · rename_i hh; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      have hk1 := (num_lt h).mp hh.1
      have hz := (zero _ hk1).mp hh.2
      rw [e1] at hk1 hz
      have e2 : (pc + 2).toNat = pc.toNat + 2 := SlabCursor.u32_add_toNat (k := 2) (by show _ + 2 < _; omega)
      right
      refine ⟨_, _, _, _, rfl, by rw [e2, o]; rfl, ?_⟩
      have B1 := rn fl (by decide) (R.flags.same (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun _ _ _ => ⟨hk1, hz⟩) (by rw [o]; rfl) (by rw [o]; rfl)
      have R2 := B1.read.next hk1 rfl (fun _ a => a) (B1.read.flags.same (fun _ k => by rw [k] at hz; cases hz) fun _ k => by rw [k] at hz; cases hz)
        (by rw [(tag_zero (hp _ hk1)).mpr hz]; decide) (fun _ _ k => by rw [k] at hz; cases hz) (fun _ k => by rw [hz] at k; exact k.elim nofun False.elim) (fun _ _ k => by rw [hz] at k; cases k)
        (fun _ k => by rw [k] at hz; cases hz)
      rw [e2]
      generalize ShiftRight.shiftRight ((p.getSlotRaw pc.toNat).2 - tv) (3 : UInt64) = a
      refine B1.next hk1 R2 rfl (by split <;> simp) (fun q k => ?_) (fun _ k => by rw [hz] at k; cases k) (fun _ _ k => .inl k) fun q hq k => ?_
      · split
        · exact upu _ q k
        · exact k
      · split at k
        · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
          have ca := UInt64.lt_iff_toNat_lt.mp c.1.2
          rw [UInt32.toNat_toUInt64, hN] at ca
          have ea : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; omega
          exact (tst_setBit_or _ _ _ k).imp_right fun (k : q = a.toUInt32.toNat) => .inl (k ▸ fun z => c.2 ((zero _ (by omega)).mpr z))
        · exact .inl k
    · rename_i hh; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      refine .inl ⟨_, _, rfl, .inr (.inr ⟨d, w, o, fun ⟨a, b⟩ => hh ⟨(num_lt h).mpr (by omega), (zero _ (by omega)).mpr (e1 ▸ b)⟩⟩)⟩
  | step hh bt c n w f =>
    have keep : tag ≤ 19 → Begun p S S' (pc.toNat + 1) fl v u := fun ht =>
      rn fl ht (R.flags.same (fun _ k => by rw [k] at c; cases c) fun _ k => by rw [k] at c; cases c) (fun d x k => absurd k (w d x)) bt c
    by_cases h5 : tag - 1 < 5
    · right; rw [ite_eq_left h5]
      have ht : tag ≤ 19 := by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨_, _, _, _, rfl, str ht w, e1 ▸ keep ht⟩
    · by_cases h3 : tag - 7 < 3
      · right; rw [ite_eq_right h5, ite_eq_left h3]
        have ht : tag ≤ 19 := by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨_, _, _, _, rfl, str ht w, e1 ▸ keep ht⟩
      · left
        have ht : tag = 19 := by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd (by decide) h5 | exact absurd (by decide) h3
        subst ht
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        exact ⟨_, _, rfl, .inr (.inl (by decide))⟩
  | empty hh o =>
    left; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact ⟨_, _, rfl, .inl o⟩
  | other hh =>
    left
    have r : ∀ a w : UInt32, a.toNat < 256 → w.toNat < 256 → a.toNat + w.toNat ≤ 20 → ¬ tag - a < w := fun a w h1 h2 h3 k => by have := (rng h256 h1 h2).mp k; omega
    have b : ∀ a : UInt32, a.toNat ≤ 19 → ¬ (tag == a) = true := fun a h1 k => by have := congrArg UInt32.toNat (eq_of_beq k); omega
    rw [ite_eq_right (r 1 5 (by decide) (by decide) (by decide)), ite_eq_right (r 7 3 (by decide) (by decide) (by decide)), ite_eq_right (r 10 5 (by decide) (by decide) (by decide)),
      ite_eq_right (b 6 (by decide)), ite_eq_right (b 15 (by decide)), ite_eq_right (r 16 3 (by decide) (by decide) (by decide))]
    exact ⟨_, _, rfl, .inr (.inl (by omega))⟩
end

end Trjitt.Ir.FlatOptimizer
