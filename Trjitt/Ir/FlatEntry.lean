-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatGood

/-! # The public entries, and `walks` from the program that comes in -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides HeadsWf)

theorem flagLoop_lead (p : PackedIrProg) (l : ByteArray) : ∀ rem i fl, scanProgFlagsLoop (withLead p l) rem i fl = scanProgFlagsLoop p rem i fl
  | 0, _, _ => rfl
  | r + 1, i, fl => by rw [flagLoop_step, flagLoop_step]; exact flagLoop_lead p l r (i + 1) _

theorem Plain.lead {p : PackedIrProg} (h : Plain 19 p) (l : ByteArray) : Plain 19 (withLead p l) :=
  ⟨⟨h.slots, h.lt, h.pos, h.entry⟩, fun q hq => ⟨(h.at_ q hq).code, (h.at_ q hq).regs⟩, h.tags, h.wide⟩

theorem FlagsOk.lead {p : PackedIrProg} {f : UInt32} (h : FlagsOk p f) (l : ByteArray) : FlagsOk (withLead p l) f := by
  refine ⟨?_, h.callx⟩
  have : scanProgFlags (withLead p l) = scanProgFlags p := flagLoop_lead p l _ _ _
  rw [this]; exact h.calls

theorem withLead_self {p : PackedIrProg} (h : p.leaders.numBits = p.numSlots) : withLead p p.leaders.bytes = p := by
  cases p with | mk a b c d e f g => cases f with | mk x y => cases h; rfl

section
variable (p : PackedIrProg) (h : Plain 19 p) (hb : p.leaders.numBits = p.numSlots ∧ p.leaders.bytes.size = (p.numSlots + 7) / 8) (he : p.isLeader p.entryPc = true) (own : Bool) (first : Starts)
  (hf : FlagsOk p first.flags) (ho : own = true → (∀ q < p.numSlots, DirectEntries.agrees p q = true) ∧ Entries p first.pub)
include h hb he hf ho

/-- The set that `walks` starts from. -/
def firstLead : ByteArray :=
  if first.flags &&& 2 != 0 && own then setBit (setBit first.pub 0) p.entryPc.toUInt32 else p.leaders.bytes.copySlice 0 (fresh (setSize p.numSlots.toUInt32) 11) 0 p.leaders.bytes.size

omit h hb he hf ho in
theorem slot32 {q : Nat} (h : p.numSlots < 2 ^ 27) (hq : q ≤ p.numSlots) : q.toUInt32.toNat = q := Nat.mod_eq_of_lt (by omega)

theorem firstLead_size : ((firstLead p own first).size = (setSize p.numSlots.toUInt32).toNat + 64 ∨ (firstLead p own first).size = (setSize p.numSlots.toUInt32).toNat + 88) ∧
    bit (firstLead p own first) p.entryPc.toUInt32 = true := by
  have hs := sizeOf_set h.lt
  have hlt := h.lt
  have hen := h.entry
  have ee := slot32 p h.lt (Nat.le_of_lt h.entry)
  unfold firstLead
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have E := (ho hc.2).2
    refine ⟨.inl (by rw [size_setBit, size_setBit]; exact E.size), ?_⟩
    rw [bit_test _ 0]
    exact tst_setBit_self _ _ (by rw [size_setBit, E.size, ee]; omega)
  · have fs : (fresh (setSize p.numSlots.toUInt32) 11).size = (setSize p.numSlots.toUInt32).toNat + 88 := fresh_size _ _ (by rw [hs]; show _ + 8 * 11 < _; omega) (by decide)
    obtain ⟨c1, c2⟩ := copy_extract p.leaders.bytes (fresh (setSize p.numSlots.toUInt32) 11) (by rw [fs, hb.2]; omega)
    refine ⟨.inr (c2.trans fs), ?_⟩
    have := lead_bit p (p.leaders.bytes.copySlice 0 (fresh (setSize p.numSlots.toUInt32) 11) 0 p.leaders.bytes.size) p.leaders.bytes.size p.entryPc (by rw [hb.2]; omega) (by rw [c2, fs, hb.2]; omega) (by omega)
    rw [← this, c1, withLead_self hb.1]; exact he

/-- A slot of the first set is one of the input's leaders, or an entry for a `callx`. -/
theorem firstLead_cases (q : Nat) (hq : q < p.numSlots) (hbit : bit (firstLead p own first) q.toUInt32 = true) :
    p.isLeader q = true ∨ (own = true ∧ (q = 0 ∨ q = p.entryPc ∨ bit first.pub q.toUInt32 = true)) := by
  have hs := sizeOf_set h.lt
  have hlt := h.lt
  have eq := slot32 p h.lt (Nat.le_of_lt hq)
  have ee := slot32 p h.lt (Nat.le_of_lt h.entry)
  unfold firstLead at hbit
  split at hbit
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    refine .inr ⟨hc.2, ?_⟩
    rw [bit_test _ 0] at hbit
    rcases tst_setBit_or _ _ _ hbit with k | k
    · rcases tst_setBit_or _ _ _ k with k | k
      · exact .inr (.inr (by rw [bit_test _ 0]; exact k))
      · exact .inl (by rw [eq] at k; exact k)
    · exact .inr (.inl (by rw [eq, ee] at k; exact k))
  · left
    have fs : (fresh (setSize p.numSlots.toUInt32) 11).size = (setSize p.numSlots.toUInt32).toNat + 88 := fresh_size _ _ (by rw [hs]; show _ + 8 * 11 < _; omega) (by decide)
    obtain ⟨c1, c2⟩ := copy_extract p.leaders.bytes (fresh (setSize p.numSlots.toUInt32) 11) (by rw [fs, hb.2]; omega)
    have := lead_bit p (p.leaders.bytes.copySlice 0 (fresh (setSize p.numSlots.toUInt32) 11) 0 p.leaders.bytes.size) p.leaders.bytes.size q (by rw [hb.2]; omega) (by rw [c2, fs, hb.2]; omega) (by omega)
    rw [← this, c1, withLead_self hb.1] at hbit; exact hbit

theorem firstLead_calls (hown : own = true) (hx : HasCallx p) (q : Nat) (hq : q + 1 < p.numSlots) (hc : (p.getSlot q).isCall = true) : bit (firstLead p own first) (q + 1).toUInt32 = true := by
  have E := (ho hown).2
  unfold firstLead
  rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨by simpa using hf.callx.mpr hx, hown⟩), bit_test _ 0]
  have := E.behind q hq hc
  rw [bit_test _ 0] at this
  exact tst_setBit_mono _ _ _ (tst_setBit_mono _ _ _ this)

variable (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (raw : ByteArray) (hr : raw = p.rawText ∨ (raw = .empty ∧ CallsShown p)) (hm : Marked p first.bits) (hsm : p.numSlots < 2 ^ 24)
include hr hm hsm

theorem walks_good :
    let r := walks p.version p.cfg p.entryPc p.numSlots.toUInt32 hn p.slots p.leaders.bytes raw own first
    Good { p with slots := r.s, leaders := ⟨p.numSlots, r.lead⟩ } p := by
  have hlt := h.lt
  have hs := sizeOf_set h.lt
  intro r
  have hr0 : r = (let t := tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots raw own first.bits (firstLead p own first)
      if t.H.size == 0 then ⟨p.slots, p.leaders.bytes⟩
      else rear p.version p.cfg p.entryPc p.numSlots.toUInt32 p.slots (t.lead.extract 0 p.leaders.bytes.size) first.flags t
        (dfs t.nb ((t.nb <<< 2) + 4) 0 (entered t).B (entered t).order (fresh ((t.nb <<< 2) + 4) 4) (entered t).left t.nb)) := walks_eq ..
  obtain ⟨z1, z2⟩ := firstLead_size p h hb he own first hf ho
  have T := tables_ok p h hn first.bits (firstLead p own first) raw own hm z1 z2 hr
  have M := tables_mono p hn first.bits (firstLead p own first) raw own
  dsimp only at hr0 T
  generalize ht : tables p.numSlots.toUInt32 hn p.entryPc.toUInt32 p.slots raw own first.bits (firstLead p own first) = t at hr0 T M
  split at hr0
  · rw [hr0]
    have : ({ p with slots := p.slots, leaders := ⟨p.numSlots, p.leaders.bytes⟩ } : PackedIrProg) = p := withLead_self hb.1
    show Good { p with slots := p.slots, leaders := ⟨p.numSlots, p.leaders.bytes⟩ } p
    rw [this]; exact .refl p
  · rename_i hH
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := T (by simpa using hH)
    have ts : (p.numSlots + 7) / 8 ≤ t.lead.size := by rw [t6]; omega
    let q := withLead p (t.lead.extract 0 ((p.numSlots + 7) / 8))
    have qs : q.leaders.bytes.size = (p.numSlots + 7) / 8 := by
      show (t.lead.extract 0 _).size = _
      rw [ByteArray.size_extract]; omega
    have ql : ∀ x < p.numSlots, q.isLeader x = bit t.lead x.toUInt32 := fun x hx => lead_bit p t.lead _ x (by omega) ts (by omega)
    have K : Kept q p := by
      cases hown : own with
      | false =>
        have e : q = p := by
          show withLead p (t.lead.extract 0 _) = p
          rw [t5 hown]
          unfold firstLead
          rw [hown, Bool.and_false, ite_eq_right (by decide), ← hb.2]
          have fs : (fresh (setSize p.numSlots.toUInt32) 11).size = (setSize p.numSlots.toUInt32).toNat + 88 := fresh_size _ _ (by rw [hs]; show _ + 8 * 11 < _; omega) (by decide)
          rw [(copy_extract p.leaders.bytes (fresh (setSize p.numSlots.toUInt32) 11) (by rw [fs, hb.2]; omega)).1]
          exact withLead_self hb.1
        rw [e]
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, id, id, fun a b => ⟨a, b⟩, fun _ _ _ _ _ => OutcomeObsEq.refl _⟩
      | true =>
        obtain ⟨ha, E⟩ := ho hown
        refine lead_kept p _ ha (Nat.le_of_eq qs.symm) ?_ (fun hx x hx1 hc => ?_) (fun F x hx hl => ?_)
        · show q.isLeader p.entryPc = true
          rw [ql _ h.entry]; exact M _ z2
        · show q.isLeader (x + 1) = true
          rw [ql _ hx1]; exact M _ (firstLead_calls p h hb he own first hf ho hown hx x hx1 hc)
        · have hl : q.isLeader x = true := hl
          rw [ql x hx] at hl
          have on : ∀ {y}, y < p.numSlots → p.getSlot y ≠ .empty → Strides p 0 y := fun hy hne => strides_of_agrees ha _ hy hne
          rcases t8 x hx hl with k | ⟨-, k⟩
          · rcases firstLead_cases p h hb he own first hf ho x hx k with k | ⟨-, rfl | rfl | k⟩
            · exact F.leader hx k
            · exact .refl _
            · exact F.entry hx
            · rcases E.heads x hx k with k' | ⟨a, rfl, k'⟩ | ⟨a, ha', k1, k2⟩
              · exact on hx k'
              · have ne : p.getSlot a ≠ .empty := fun e => by rw [e] at k'; rcases k' with k' | k' <;> cases k'
                have := (on (by omega) ne).snoc
                rcases k' with k' | k'
                · have e : (p.getSlot a).slotStride = 1 := by generalize p.getSlot a = op at k'; cases op <;> first | rfl | cases k'
                  rwa [e] at this
                · rw [k'] at this; exact this
              · have ne : p.getSlot a ≠ .empty := fun e => by rw [e] at k1; cases k1
                have to : x ∈ Trjitt.Backend.Reach.starts p a (p.getSlot a) := by
                  have tg := h.tags a ha'
                  rw [(h.at_ a ha').tag] at tg
                  unfold HasFlowEdge at k2
                  generalize p.getSlot a = op at k1 k2 tg
                  cases op <;> first | exact k2.elim | (simp [Trjitt.Backend.Reach.starts, Trjitt.Backend.Reach.successors, k2]; done) | exact absurd tg (by simp only [tagNo]; decide) | (cases k1; done) | (rcases k2 with k2 | k2 <;> simp [Trjitt.Backend.Reach.starts, Trjitt.Backend.Reach.successors, k2])
                exact F.lands (on ha' ne) ha' k1 to hx
          · exact on hx k
    have ht' : Tabled q t := ⟨t1, t2, t3, t4, t7⟩
    have em := entered_marks ht' h.lt
    let o := entered t
    let d := dfs t.nb ((t.nb <<< 2) + 4) 0 o.B o.order (fresh ((t.nb <<< 2) + 4) 4) o.left t.nb
    have dm : Marks3 d.B t.B t.nb.toNat := by
      have k := dfs_ok t.nb ((t.nb <<< 2) + 4) 0 o.B o.order (fresh ((t.nb <<< 2) + 4) 4) o.left t.nb (by rw [em.size]; exact t1.size) (by omega)
      exact Marks3.trans ⟨k.1, k.2.1, k.2.2⟩ em
    have G2 := rest_good q (h.lead _) hsm ⟨rfl, qs⟩ first (hf.lead _) t ht' d dm
    rw [hb.2] at hr0
    rw [show r = rear q.version q.cfg q.entryPc q.numSlots.toUInt32 q.slots q.leaders.bytes first.flags t d from hr0]
    exact {
      hdr := G2.hdr.trans K.hdr
      entry := G2.entry.trans K.entry
      wf := fun w => G2.wf (K.wf w)
      opWf := fun w => G2.opWf (K.opWf w)
      ir := fun w => G2.ir (K.ir w (h.fresh w)).1
      sound := fun sys hs fuel vm e => (G2.sound sys hs fuel vm (e.transport K.entry)).trans (K.sound sys hs fuel vm e) }
end

end Trjitt.Ir.FlatOptimizer
