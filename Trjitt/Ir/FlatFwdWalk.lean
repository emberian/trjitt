-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdLockstep
import Trjitt.Ir.FlatFwdJoin
import Trjitt.Ir.FlatFwdArms3

/-!
# What holds between two steps of `forward`

`G q` is what is known in front of slot `q`: `True` for a slot not walked yet. `Base` says it of the whole program and of every block that has been left; `Cur` says it of the block that is open.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## Blocks -/

section
variable {p : PackedIrProg} {B : ByteArray} {nb : Nat}

theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.lt_last (h : Blocks p B nb) : ∀ (k a : Nat), nb - a = k → a < nb → stop B a ≤ p.numSlots := by
  intro k
  induction k with
  | zero => intro a e h; omega
  | succ k ih =>
    intro a e ha
    by_cases hlast : a + 1 < nb
    · have h1 := ih (a + 1) (by omega) hlast
      have h2 := h.lt (a + 1) hlast
      have h3 := h.next a hlast
      omega
    · have : a = nb - 1 := by omega
      subst this; rw [h.last]; exact Nat.le_refl _
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.stop_le (h : Blocks p B nb) {a : Nat} (ha : a < nb) : stop B a ≤ p.numSlots := h.lt_last _ a rfl ha
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.sorted (h : Blocks p B nb) {a b : Nat} (hab : a < b) (hb : b < nb) : stop B a ≤ first B b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := h.next b hb
    by_cases e : a = b
    · subst e; omega
    · have := ih (by omega) (by omega); have := h.lt b (by omega); omega
/-- Blocks do not overlap. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.unique (h : Blocks p B nb) {a b q : Nat} (ha : a < nb) (hb : b < nb) (h1 : first B a ≤ q ∧ q < stop B a) (h2 : first B b ≤ q ∧ q < stop B b) : a = b := by
  rcases Nat.lt_trichotomy a b with h3 | h3 | h3
  · have := h.sorted h3 hb; omega
  · exact h3
  · have := h.sorted h3 ha; omega
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.count (h : Blocks p B nb) : nb ≤ p.numSlots := by
  have : ∀ a < nb, a ≤ first B a := fun a => by
    induction a with
    | zero => intro _; omega
    | succ a ih => intro ha; have := ih (by omega); have := h.lt a (by omega); have := h.next a ha; omega
  have h1 := this (nb - 1) (by have := h.pos; omega)
  have h2 := h.lt (nb - 1) (by have := h.pos; omega)
  rw [h.last] at h2; have := h.pos; omega
/-- A block starts nowhere inside another. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.inside (h : Blocks p B nb) {b t : Nat} (hb : b < nb) (h1 : first B b < t) (h2 : t < stop B b) : ¬ IsStart B nb t := fun ⟨a, ha, e⟩ => by
  have := h.unique ha hb ⟨Nat.le_of_eq e, by have := h.lt a ha; omega⟩ ⟨by omega, h2⟩
  subst this; omega
theorem _root_.Trjitt.Ir.FlatOptimizer.Blocks.after (h : Blocks p B nb) {b : Nat} (hb : b < nb) (hn : stop B b < p.numSlots) : IsStart B nb (stop B b) := by
  by_cases e : b + 1 < nb
  · exact ⟨b + 1, e, (h.next b e).symm⟩
  · have : b = nb - 1 := by omega
    subst this; rw [h.last] at hn; omega
end

/-! ## Edges -/

theorem span_le (op : IrOpView) : 1 ≤ span op ∧ span op ≤ 2 := by cases op <;> exact ⟨by simp [span], by simp [span]⟩

theorem edge_span {p : PackedIrProg} {q t : Nat} (h : HasFlowEdge p q t) (h0 : Early (p.getSlot q)) (ht : (p.getSlot q).isBlockTerminator = false) : t = q + span (p.getSlot q) ∧ p.getSlot q ≠ .empty := by
  unfold HasFlowEdge at h
  generalize p.getSlot q = op at h h0 ht
  cases op <;> first | exact h.elim | exact h0.elim | exact Bool.noConfusion ht | exact ⟨h, fun e => by cases e⟩

theorem Leads.mono {p : PackedIrProg} {op : IrOpView} {K K' Q Q' : VmState → Prop} (h : Leads p op K Q) (hk : ∀ vm, K' vm → K vm) (hq : ∀ vm, Q vm → Q' vm) : Leads p op K' Q' :=
  fun s a b h1 h2 h3 h4 => hq _ (h s a b h1 h2 (hk _ h3) h4)

/-! ## The state -/

/-- What stays the same during the walk. -/
structure Env0 (p : PackedIrProg) (B0 : ByteArray) (nb : Nat) (C : Ctx) : Prop where
  plain : Plain 19 p
  small : p.numSlots < 2 ^ 24
  blocks : Blocks p B0 nb
  clear : Clear B0 nb 0xF0
  ctx   : CtxOf p nb C

/-- Where block `a` left its record, and that it has one. -/
def recW (B : ByteArray) (a : Nat) : UInt32 := wordOf B a 16
def Walked1 (B : ByteArray) (a : Nat) : Prop := wordOf B a 28 &&& 16 ≠ 0
def Left (B : ByteArray) (a : Nat) : Prop := wordOf B a 28 &&& 48 = 48

/-- `K` holds at the start of block `t`, because it holds behind each block that leads there. -/
structure Entered (p : PackedIrProg) (B0 : ByteArray) (C : Ctx) (X B : ByteArray) (t : Nat) (K : VmState → Prop) : Prop where
  deg    : degree B0 t ≠ 3
  lead   : ¬ (C.callx = true ∧ wordOf B0 t 28 &&& 4 ≠ 0)
  first  : degree B0 t ≠ 0 → Left B (wordOf B0 t 20).toNat ∧ ∀ vm, InX p.cfg X (recW B (wordOf B0 t 20).toNat) vm → K vm
  second : degree B0 t = 2 → Left B (wordOf B0 t 24).toNat ∧ ∀ vm, InX p.cfg X (recW B (wordOf B0 t 24).toNat) vm → K vm

/-- `cur`: the block that is open, `nb` if none is. -/
structure Base (p : PackedIrProg) (B0 : ByteArray) (nb : Nat) (C : Ctx) (G : Nat → VmState → Prop) (cur i : Nat) (s X B : ByteArray) : Prop where
  ssize : s.size = p.slots.size
  xsize : X.size ≤ 144 * i
  bsize : B.size = B0.size
  words : ∀ b < nb, ∀ k, k % 4 = 0 → k ≤ 24 → k ≠ 16 → wordOf B b k = wordOf B0 b k
  keep  : ∀ b < nb, ¬ Walked1 B b → wordOf B b 28 = wordOf B0 b 28
  flags : ∀ b < nb, wordOf B b 28 &&& 0xFFFFFFCF = wordOf B0 b 28 &&& 0xFFFFFFCF
  slot  : ∀ q < p.numSlots, ∃ op', rawAt s q = op'.encodeSlot ∧ Became p (G q) op' (p.getSlot q)
  inner : ∀ q < p.numSlots, ∀ t < p.numSlots, HasFlowEdge p q t → ¬ IsStart B0 nb t → Leads p (p.getSlot q) (G q) (G t)
  left  : ∀ a < nb, Left B a → WfX X (recW B a) ∧ ∀ q < p.numSlots, ∀ t, HasFlowEdge p q t → EndsAt p B0 a q → Leads p (p.getSlot q) (G q) (InX p.cfg X (recW B a))
  enter : ∀ t < nb, (∀ vm, G (first B0 t) vm) ∨ Entered p B0 C X B t (G (first B0 t))
  fresh : ∀ a < nb, ¬ Walked1 B a → a ≠ cur → ∀ q, first B0 a ≤ q → q < stop B0 a → (∀ vm, G q vm) ∧ rawAt s q = rawAt p.slots q

theorem Left.walked {B : ByteArray} {a : Nat} (h : Left B a) : Walked1 B a := fun e => by
  have : wordOf B a 28 &&& 48 &&& 16 = 0 := by rw [UInt32.and_assoc, show (48 : UInt32) &&& 16 = 16 from rfl]; exact e
  rw [h] at this; exact absurd this (by decide)

/-- The block that is open, with the cursor in front of slot `pc`. -/
structure Cur (p : PackedIrProg) (B0 : ByteArray) (nb : Nat) (C : Ctx) (G : Nat → VmState → Prop) (b : Nat) (pc e : UInt32) (c o l k : UInt64) (live : UInt32) (s F X T B : ByteArray) : Prop where
  lt     : b < nb
  new    : ¬ Walked1 B b
  end_   : e.toNat = stop B0 b
  low    : first B0 b ≤ pc.toNat
  high   : pc ≤ e
  wf     : WfF c o l k F
  runs   : Runs T live (first B0 b) pc.toNat
  acc    : ∀ j < seen T, ∃ op', rawAt s (slotAt T j) = op'.encodeSlot ∧ IsAccess op'
  ahead  : ∀ q, pc.toNat ≤ q → q < stop B0 b → (∀ vm, G q vm) ∧ rawAt s q = rawAt p.slots q
  start  : pc.toNat = first B0 b → (∀ vm, Holds p c o l k F vm) ∨ Entered p B0 C X B b (Holds p c o l k F)
  arrive : first B0 b < pc.toNat → ∀ q < p.numSlots, ∀ t, HasFlowEdge p q t → (q + 1 = pc.toNat ∨ (q + 2 = pc.toNat ∧ p.getSlot (q + 1) = .empty)) → Leads p (p.getSlot q) (G q) (Holds p c o l k F)

section
variable {p : PackedIrProg} {B0 : ByteArray} {nb : Nat} {C : Ctx} (E : Env0 p B0 nb C)
include E

theorem Env0.raw {q : Nat} (hq : q < p.numSlots) : rawAt p.slots q = (p.getSlot q).encodeSlot := by
  rw [(E.plain.at_ q hq).code, PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast; dsimp only
  rw [ite_eq_left (by rw [E.plain.slots]; omega)]; rfl
theorem Env0.early {q : Nat} (hq : q < p.numSlots) : Early (p.getSlot q) := early_of (by rw [(E.plain.at_ q hq).code]; exact E.plain.tags q hq)

/-- Set what is known in front of slot `n`. -/
def set (G : Nat → VmState → Prop) (n : Nat) (K : VmState → Prop) : Nat → VmState → Prop := fun q => if q = n then K else G q
omit E in
theorem set_self (G : Nat → VmState → Prop) (n : Nat) (K : VmState → Prop) : set G n K n = K := ite_eq_left rfl
omit E in
theorem set_ne (G : Nat → VmState → Prop) {n q : Nat} (K : VmState → Prop) (h : q ≠ n) : set G n K q = G q := ite_eq_right h

/-- **One slot.** -/
theorem slot_step {G : Nat → VmState → Prop} {i b pc e : UInt32} {c o l k : UInt64} {live : UInt32} {s F X T B : ByteArray} (hB : Base p B0 nb C G b.toNat i.toNat s X B)
    (hC : Cur p B0 nb C G b.toNat pc e c o l k live s F X T B) (hpc : pc < e) :
    ∃ G' pc' c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b pc' e c' o' l' k' live' s' F' X T' B ∧ pc.toNat < pc'.toNat ∧
      Base p B0 nb C G' b.toNat i.toNat s' X B ∧ Cur p B0 nb C G' b.toNat pc' e c' o' l' k' live' s' F' X T' B := by
  have hlt := UInt32.lt_iff_toNat_lt.mp hpc
  have he := hC.end_
  have hn := E.blocks.stop_le hC.lt
  have hq : pc.toNat < p.numSlots := by omega
  have hsm := E.small
  obtain ⟨a1, a2⟩ := hC.ahead pc.toNat (Nat.le_refl _) (by omega)
  have here : Here p nb C (p.getSlot pc.toNat) pc e c o l k s F := ⟨hpc, by omega, by rw [hB.ssize, E.plain.slots]; omega, a2.trans (E.raw hq), E.ctx, hC.wf⟩
  have hwide : ∀ d v, p.getSlot pc.toNat = .lddw d v → pc + 1 < e := fun d v h => by
    rw [UInt32.lt_iff_toNat_lt, at_add (by show _ + 1 < _; omega)]
    show pc.toNat + 1 < e.toNat
    by_cases h1 : pc.toNat + 1 = e.toNat
    · exact absurd h (by have := E.blocks.whole _ hC.lt d v; rwa [show stop B0 b.toNat - 1 = pc.toNat by omega] at this)
    · omega
  obtain ⟨pc', e1, e2, c', o', l', k', live', s', F', T', eq, adv, hemp⟩ := step_ok here (E.early hq) (E.plain.at_ _ hq).small hwide i b live X T B
  obtain ⟨⟨op', put, rec⟩, z, wf', leads⟩ := adv
  have hspan : 1 ≤ span (p.getSlot pc.toNat) ∧ span (p.getSlot pc.toNat) ≤ 2 := span_le _
  have hspan2 : span (p.getSlot pc.toNat) = 2 → p.getSlot (pc.toNat + 1) = .empty := fun h => by
    generalize hop : p.getSlot pc.toNat = op at h
    cases op with
    | lddw d v => exact (E.plain.wide _ hq d v hop).2
    | _ => cases h
  let K := Holds p c o l k F
  have run' : Runs T' live' (first B0 b.toNat) pc'.toNat ∧ ∀ j < seen T', ∃ op', rawAt s' (slotAt T' j) = op'.encodeSlot ∧ IsAccess op' := by
    have old : ∀ j < seen T, ∃ op', rawAt s' (slotAt T j) = op'.encodeSlot ∧ IsAccess op' := fun j hj => by
      rw [put.others _ (by have := hC.runs.slot j hj; omega)]; exact hC.acc j hj
    cases rec with
    | none h hl => subst h; exact ⟨hC.runs.on hl (by omega), old⟩
    | one isOpen base lo bytes h hb ho hl ha =>
      subst h
      obtain ⟨r1, r2, r3, r4⟩ := access_ok T live pc base lo bytes hC.runs (by omega) hb ho (Nat.le_refl _) hl
      refine ⟨r1.on (fun _ _ h => h) (by omega), fun j hj => ?_⟩
      rw [r2] at hj
      by_cases hj1 : j < seen T
      · rw [r4 j hj1]; exact old j hj1
      · rw [show j = seen T by omega, r3]; exact ⟨op', put.slot, ha⟩
  refine ⟨set G pc.toNat K, pc', c', o', l', k', live', s', F', T', eq, by omega, ?_, ?_⟩
  · refine ⟨put.size.trans hB.ssize, hB.xsize, hB.bsize, hB.words, hB.keep, hB.flags, fun q hq' => ?_, fun q hq' t ht hedge hst => ?_, fun a ha hl => ?_, fun t ht => ?_, fun a ha hw hne q h1 h2 => ?_⟩
    · by_cases hqe : q = pc.toNat
      · subst hqe; rw [set_self]; exact ⟨op', put.slot, put.became⟩
      · rw [set_ne _ _ hqe, put.others q hqe]; exact hB.slot q hq'
    · have hnt : (p.getSlot q).isBlockTerminator = false := by
        cases h : (p.getSlot q).isBlockTerminator with
        | false => rfl
        | true => exact absurd (E.blocks.jumps q hq' t ht h hedge) hst
      by_cases hte : t = pc.toNat
      · subst hte
        rw [set_self]
        have hsp := (edge_span hedge (E.early hq') hnt).1
        have hs2 : 1 ≤ span (p.getSlot q) ∧ span (p.getSlot q) ≤ 2 := span_le _
        have hqne : q ≠ pc.toNat := by omega
        rw [set_ne _ _ hqne]
        refine hC.arrive ?_ q hq' _ hedge ?_
        · have := hC.low
          by_cases hx : first B0 b.toNat = pc.toNat
          · exact absurd ⟨b.toNat, hC.lt, hx⟩ hst
          · omega
        · by_cases h1 : span (p.getSlot q) = 1
          · left; omega
          · right; refine ⟨by omega, ?_⟩
            generalize hop : p.getSlot q = op at h1
            cases op with
            | lddw d v => exact (E.plain.wide _ hq' d v hop).2
            | _ => exact absurd rfl h1
      · rw [set_ne _ _ hte]
        by_cases hqe : q = pc.toNat
        · subst hqe; exact (hB.inner _ hq' t ht hedge hst).mono (fun vm _ => a1 vm) (fun _ h => h)
        · rw [set_ne _ _ hqe]; exact hB.inner q hq' t ht hedge hst
    · obtain ⟨w, f⟩ := hB.left a ha hl
      refine ⟨w, fun q hq' t hedge hend => ?_⟩
      by_cases hqe : q = pc.toNat
      · subst hqe; exact (f _ hq' t hedge hend).mono (fun vm _ => a1 vm) (fun _ h => h)
      · rw [set_ne _ _ hqe]; exact f q hq' t hedge hend
    · by_cases hte : first B0 t = pc.toNat
      · have : t = b.toNat := E.blocks.unique ht hC.lt ⟨Nat.le_of_eq hte, by have := E.blocks.lt t ht; omega⟩ ⟨hC.low, by omega⟩
        subst this
        rw [hte, set_self]; exact hC.start hte.symm
      · rw [set_ne _ _ hte]; exact hB.enter t ht
    · have hqe : q ≠ pc.toNat := fun e => hne (E.blocks.unique ha hC.lt ⟨h1, h2⟩ ⟨by have := hC.low; omega, by omega⟩)
      rw [set_ne _ _ hqe, put.others q hqe]; exact hB.fresh a ha hw hne q h1 h2
  · refine ⟨hC.lt, hC.new, he, by have := hC.low; omega, UInt32.le_iff_toNat_le.mpr e2, wf', run'.1, run'.2, fun q h1 h2 => ?_, fun h => by have := hC.low; omega, fun _ q hq' t hedge hor => ?_⟩
    · rw [set_ne _ _ (by omega : q ≠ pc.toNat), put.others q (by omega)]; exact hC.ahead q (by omega) h2
    · by_cases hqe : q = pc.toNat
      · subst hqe; rw [set_self]; exact leads
      · -- the slot in front is the second half of an `lddw`, or is one itself
        rcases hor with h1 | ⟨h1, h2⟩
        · have : span (p.getSlot pc.toNat) = 2 := by omega
          have := hspan2 this
          rw [show pc.toNat + 1 = q by omega] at this
          unfold HasFlowEdge at hedge; rw [this] at hedge; exact hedge.elim
        · have h3 : q + 1 = pc.toNat := by omega
          rw [h3] at h2
          exact .true _ _ _ _ (hemp h2)

/-- All slots of the block. -/
theorem slots_walk : ∀ (m : Nat) {G : Nat → VmState → Prop} {i b pc e : UInt32} {c o l k : UInt64} {live : UInt32} {s F X T B : ByteArray}, e.toNat - pc.toNat = m → Base p B0 nb C G b.toNat i.toNat s X B →
    Cur p B0 nb C G b.toNat pc e c o l k live s F X T B →
    ∃ G' c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b e e c' o' l' k' live' s' F' X T' B ∧ Base p B0 nb C G' b.toNat i.toNat s' X B ∧
      Cur p B0 nb C G' b.toNat e e c' o' l' k' live' s' F' X T' B := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G i b pc e c o l k live s F X T B hm hB hC
    by_cases hpc : pc < e
    · obtain ⟨G', pc', c', o', l', k', live', s', F', T', eq, hlt, hB', hC'⟩ := slot_step E hB hC hpc
      have hlt2 := UInt32.lt_iff_toNat_lt.mp hpc
      obtain ⟨G2, c2, o2, l2, k2, live2, s2, F2, T2, eq2, hB2, hC2⟩ := ih (e.toNat - pc'.toNat) (by omega) rfl hB' hC'
      exact ⟨G2, c2, o2, l2, k2, live2, s2, F2, T2, eq.trans eq2, hB2, hC2⟩
    · have : pc = e := by
        apply UInt32.toNat_inj.mp
        have h1 := UInt32.le_iff_toNat_le.mp hC.high
        have h2 : ¬ pc.toNat < e.toNat := fun h => hpc (UInt32.lt_iff_toNat_lt.mpr h)
        omega
      subst this
      exact ⟨G, c, o, l, k, live, s, F, T, rfl, hB, hC⟩

end

end Trjitt.Ir.FlatOptimizer.Fwd
