import Trjitt.Backend.X64XmmPlanProofs
import Trjitt.Backend.MachPlanSliceProofs

/-!
# Live windows of the XMM planner

`X64Xmm.plan` keeps a list of live window certificates while it scans the slices. This file
proves what that list satisfies at every `request`, and what the final plan therefore
guarantees: the two committed save slots of a hint are different registers, and every consumer
hint names a producer whose hint commits the same register, whose guard covers the consumer's,
and from which only operations that keep the guard's base register were scanned.
-/

namespace Trjitt.Backend.X64XmmLiveProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Xmm Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64XmmPlanProofs

/-! ## 1. Hint fields under the writes of `request` -/

theorem saveHint_fields (p : Plan) (w : Window) (k : Nat) :
    (hint (saveHint p w) k).first = (hint p k).first ∧
    (hint (saveHint p w) k).second = (hint p k).second ∧
    (hint (saveHint p w) k).save0 =
      (if w.pc = k ∧ w.pc < p.size ∧ (w.g.winSlot == 0) = true then w.xmm else (hint p k).save0) ∧
    (hint (saveHint p w) k).save1 =
      (if w.pc = k ∧ w.pc < p.size ∧ (w.g.winSlot == 0) = false then w.xmm
       else (hint p k).save1) := by
  unfold saveHint
  rw [hint_set!, getElem!_eq_hint]
  by_cases hc : w.pc = k ∧ w.pc < p.size
  · rw [ite_pos' hc]
    obtain ⟨rfl, hlt⟩ := hc
    cases hw : (w.g.winSlot == 0) <;> simp [hlt]
  · rw [ite_neg' hc]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [ite_neg'] <;> exact fun h => hc ⟨h.1, h.2.1⟩

theorem saveHint_masks (p : Plan) (w : Window) (k : Nat) :
    (hint (saveHint p w) k).incoming = (hint p k).incoming ∧
    (hint (saveHint p w) k).invalidate = (hint p k).invalidate := by
  unfold saveHint
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem saveHint_marked {p : Plan} {e : Event} {bit : UInt16} (w : Window) (h : Marked p e bit) :
    Marked (saveHint p w) e bit := by
  unfold Marked at *
  rw [(saveHint_masks p w _).1, (saveHint_masks p w _).2]
  exact h

theorem markStep_win (events : Array Event) (mask : UInt16) (p : Plan) (i k : Nat) :
    (hint (markStep events mask p i) k).first = (hint p k).first ∧
    (hint (markStep events mask p i) k).second = (hint p k).second ∧
    (hint (markStep events mask p i) k).save0 = (hint p k).save0 ∧
    (hint (markStep events mask p i) k).save1 = (hint p k).save1 := by
  unfold markStep
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem markAll_win (s : State) (w : Window) (p : Plan) (k : Nat) :
    (hint (markAll s w p) k).first = (hint p k).first ∧
    (hint (markAll s w p) k).second = (hint p k).second ∧
    (hint (markAll s w p) k).save0 = (hint p k).save0 ∧
    (hint (markAll s w p) k).save1 = (hint p k).save1 :=
  foldl_preserve (markStep s.events (1 <<< w.xmm.toUInt16))
    (fun q => (hint q k).first = (hint p k).first ∧ (hint q k).second = (hint p k).second ∧
      (hint q k).save0 = (hint p k).save0 ∧ (hint q k).save1 = (hint p k).save1) _
    (fun b a _ hb => by
      obtain ⟨h1, h2, h3, h4⟩ := markStep_win s.events (1 <<< w.xmm.toUInt16) b a k
      exact ⟨h1.trans hb.1, h2.trans hb.2.1, h3.trans hb.2.2.1, h4.trans hb.2.2.2⟩)
    _ ⟨rfl, rfl, rfl, rfl⟩

theorem markAll_marked_mono (s : State) (w : Window) (p : Plan) {e : Event} {bit : UInt16}
    (h : Marked p e bit) : Marked (markAll s w p) e bit :=
  foldl_preserve (markStep s.events (1 <<< w.xmm.toUInt16)) (fun q => Marked q e bit) _
    (fun _ _ _ hb => markStep_marked_mono _ _ _ _ hb) _ h

theorem setUse_fields (p : Plan) (pc : Nat) (second : Bool) (u : Use) (k : Nat) :
    (hint (setUse p pc second u) k).save0 = (hint p k).save0 ∧
    (hint (setUse p pc second u) k).save1 = (hint p k).save1 ∧
    (hint (setUse p pc second u) k).first =
      (if pc = k ∧ pc < p.size ∧ second = false then u else (hint p k).first) ∧
    (hint (setUse p pc second u) k).second =
      (if pc = k ∧ pc < p.size ∧ second = true then u else (hint p k).second) := by
  unfold setUse
  rw [hint_set!, getElem!_eq_hint]
  by_cases hc : pc = k ∧ pc < p.size
  · rw [ite_pos' hc]
    obtain ⟨rfl, hlt⟩ := hc
    cases second <;> simp [hlt]
  · rw [ite_neg' hc]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [ite_neg'] <;> exact fun h => hc ⟨h.1, h.2.1⟩

theorem requestHit_save0 (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window)
    (k : Nat) :
    (w.pc = k → w.pc < s.hints.size → (w.g.winSlot == 0) = true →
      (hint (requestHit s pc g second w).hints k).save0 = w.xmm) ∧
    (¬(w.pc = k ∧ (w.g.winSlot == 0) = true) →
      (hint (requestHit s pc g second w).hints k).save0 = (hint s.hints k).save0) := by
  unfold requestHit
  dsimp only
  obtain ⟨u1, -, -, -⟩ := setUse_fields (markAll s w (saveHint s.hints w)) pc second (useOf s g w) k
  obtain ⟨-, -, m3, -⟩ := markAll_win s w (saveHint s.hints w) k
  obtain ⟨-, -, v3, -⟩ := saveHint_fields s.hints w k
  refine ⟨fun h1 h2 h3 => by rw [u1, m3, v3, ite_pos' ⟨h1, h2, h3⟩], fun hn => ?_⟩
  rw [u1, m3, v3, ite_neg']
  exact fun h => hn ⟨h.1, h.2.2⟩

theorem requestHit_save1 (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window)
    (k : Nat) :
    (w.pc = k → w.pc < s.hints.size → (w.g.winSlot == 0) = false →
      (hint (requestHit s pc g second w).hints k).save1 = w.xmm) ∧
    (¬(w.pc = k ∧ (w.g.winSlot == 0) = false) →
      (hint (requestHit s pc g second w).hints k).save1 = (hint s.hints k).save1) := by
  unfold requestHit
  dsimp only
  obtain ⟨-, u2, -, -⟩ := setUse_fields (markAll s w (saveHint s.hints w)) pc second (useOf s g w) k
  obtain ⟨-, -, -, m4⟩ := markAll_win s w (saveHint s.hints w) k
  obtain ⟨-, -, -, v4⟩ := saveHint_fields s.hints w k
  refine ⟨fun h1 h2 h3 => by rw [u2, m4, v4, ite_pos' ⟨h1, h2, h3⟩], fun hn => ?_⟩
  rw [u2, m4, v4, ite_neg']
  exact fun h => hn ⟨h.1, h.2.2⟩

theorem requestHit_uses (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window)
    (k : Nat) :
    (pc ≠ k → (hint (requestHit s pc g second w).hints k).first = (hint s.hints k).first ∧
      (hint (requestHit s pc g second w).hints k).second = (hint s.hints k).second) ∧
    (second = true →
      (hint (requestHit s pc g second w).hints k).first = (hint s.hints k).first) ∧
    (second = false →
      (hint (requestHit s pc g second w).hints k).second = (hint s.hints k).second) := by
  unfold requestHit
  dsimp only
  obtain ⟨-, -, u3, u4⟩ := setUse_fields (markAll s w (saveHint s.hints w)) pc second (useOf s g w) k
  obtain ⟨m1, m2, -, -⟩ := markAll_win s w (saveHint s.hints w) k
  obtain ⟨v1, v2, -, -⟩ := saveHint_fields s.hints w k
  refine ⟨fun hne => ⟨?_, ?_⟩, fun hs => ?_, fun hs => ?_⟩
  · rw [u3, ite_neg', m1, v1]
    exact fun h => hne h.1
  · rw [u4, ite_neg', m2, v2]
    exact fun h => hne h.1
  · rw [u3, ite_neg', m1, v1]
    exact fun h => by rw [hs] at h; exact Bool.noConfusion h.2.2
  · rw [u4, ite_neg', m2, v2]
    exact fun h => by rw [hs] at h; exact Bool.noConfusion h.2.2

theorem requestHit_size (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window) :
    (requestHit s pc g second w).hints.size = s.hints.size := by
  unfold requestHit setUse saveHint
  dsimp only
  rw [array_set_bang_size, markAll_size, array_set_bang_size]

theorem requestHit_marked (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window)
    {e : Event} {bit : UInt16} (h : Marked s.hints e bit) :
    Marked (requestHit s pc g second w).hints e bit := by
  unfold requestHit
  exact setUse_marked _ _ _ (markAll_marked_mono s w _ (saveHint_marked w h))

theorem request_cases (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) :
    request s pc g second = s ∨
    ((g.winSlot ≤ 1 ∧ g.baseReg ≤ 10) ∧
      (decide (g.winSlot > 1) || decide (g.baseReg > 10)) = false ∧
      ((∃ w, findWin s pc g = some w ∧ request s pc g second = requestHit s pc g second w) ∨
       request s pc g second = requestMiss s pc g)) := by
  rw [request_eq]
  split
  · exact .inl rfl
  · rename_i hg
    have hg' : g.winSlot ≤ 1 ∧ g.baseReg ≤ 10 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt8.not_lt] at hg
      exact hg
    refine .inr ⟨hg', (Bool.not_eq_true _).mp hg, ?_⟩
    split
    · rename_i w hw; exact .inl ⟨w, hw, rfl⟩
    · exact .inr rfl

/-! ## 2. The live-window invariant -/

/-- The operations a window certificate for the guard `g` survives in `X64Xmm.block`: those
    that do not write the guard's base register and are not a store through a guest pointer, a
    call, an exit or a jump. -/
def winKeptOp (g : WindowGuardPlan) (op : IrOpView) : Bool :=
  LoopSuperblock.written op &&& IrOpView.regBit g.baseReg == 0 &&
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. => false
  | _ => true

/-- Whole operations from slot `a` to slot `b`, each one kept by a certificate for `g`. -/
inductive WinPath (ir : PackedIrProg) (g : WindowGuardPlan) : Nat → Nat → Prop
  | refl (a : Nat) : WinPath ir g a a
  | snoc {a b : Nat} : WinPath ir g a b → winKeptOp g (ir.getSlot b) = true →
      WinPath ir g a (b + (ir.getSlot b).slotStride)

theorem WinPath.le {ir : PackedIrProg} {g : WindowGuardPlan} {a b : Nat} (h : WinPath ir g a b) :
    a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc _ _ ih => omega

/-- Event `e` is in front of the checks at slot `pc`: a replay of an earlier slice, or the public door of a block that starts there or earlier. -/
def Before (e : Event) (pc : Nat) : Prop := e.pc < pc ∨ (e.pc = pc ∧ e.publicEntry = true)

theorem Before.mono {e : Event} {a b : Nat} (h : Before e a) (hl : a ≤ b) : Before e b := by
  rcases h with h | ⟨h, hp⟩
  · exact .inl (Nat.lt_of_lt_of_le h hl)
  · rcases Nat.lt_or_eq_of_le hl with h' | h'
    · exact .inl (h ▸ h')
    · exact .inr ⟨h.trans h', hp⟩

/-- The hint at slot `k` copies a pointer to register `x`. -/
def Saves (p : Plan) (k : Nat) (x : UInt8) : Prop := x ≠ 0 ∧ ((hint p k).save0 = x ∨ (hint p k).save1 = x)

/-- The planner state between two slice heads. Every slice head below `Fw` has been requested
    and none at or above `Fs` has; the scan stands at slot `B`.
    * `inj`: live windows hold pairwise different XMM slots;
    * `event`: a live window was allocated at an event count not above the current one;
    * `guard`: its guard names a real window register and a real base register;
    * `path`: every operation scanned since its producer keeps its certificate;
    * `uniq`, `sv0`, `sv1`, `fresh`, `ne`: a save slot of a hint is written for one window only;
    * `top`: no slot behind a live window's producer saves into its register;
    * `evs`, `early`: the events so far are in front of the scan, those from before a window in front of its producer. -/
structure Live (ir : PackedIrProg) (Fw Fs B : Nat) (s : State) : Prop where
  size : s.hints.size = ir.numSlots
  cursor : 7 ≤ s.cursor ∧ s.cursor ≤ 12
  xmm : ∀ w ∈ s.wins, 7 ≤ w.xmm ∧ w.xmm ≤ 12
  inj : ∀ w ∈ s.wins, ∀ w' ∈ s.wins, w.xmm = w'.xmm → w = w'
  event : ∀ w ∈ s.wins, w.event ≤ s.events.size
  guard : ∀ w ∈ s.wins, w.g.winSlot ≤ 1 ∧ w.g.baseReg ≤ 10
  pc_lt : ∀ w ∈ s.wins, w.pc < Fw
  pc_in : ∀ w ∈ s.wins, w.pc < ir.numSlots
  uniq : ∀ w ∈ s.wins, ∀ w' ∈ s.wins, w.pc = w'.pc → w.g.winSlot = w'.g.winSlot → w = w'
  fresh : ∀ k, Fs ≤ k → (hint s.hints k).save0 = 0 ∧ (hint s.hints k).save1 = 0
  sv0 : ∀ w ∈ s.wins, (hint s.hints w.pc).save0 = 0 ∨
    ((hint s.hints w.pc).save0 = w.xmm ↔ (w.g.winSlot == 0) = true)
  sv1 : ∀ w ∈ s.wins, (hint s.hints w.pc).save1 = 0 ∨
    ((hint s.hints w.pc).save1 = w.xmm ↔ (w.g.winSlot == 0) = false)
  ne : ∀ k, (hint s.hints k).save0 ≠ 0 → (hint s.hints k).save1 ≠ 0 →
    (hint s.hints k).save0 ≠ (hint s.hints k).save1
  path : ∀ w ∈ s.wins, WinPath ir w.g w.pc B
  top : ∀ w ∈ s.wins, ∀ k, Saves s.hints k w.xmm → k ≤ w.pc
  evs : ∀ i, i < s.events.size → Before s.events[i]! Fs
  early : ∀ w ∈ s.wins, ∀ i, i < w.event → Before s.events[i]! w.pc

theorem Live.mono {ir : PackedIrProg} {Fw Fs B Fw' Fs' : Nat} {s : State} (h : Live ir Fw Fs B s)
    (hw : Fw ≤ Fw') (hs : Fs ≤ Fs') : Live ir Fw' Fs' B s :=
  { h with pc_lt := fun w hm => Nat.lt_of_lt_of_le (h.pc_lt w hm) hw
           fresh := fun k hk => h.fresh k (Nat.le_trans hs hk)
           evs := fun i hi => (h.evs i hi).mono hs }

theorem slot_one {a b : UInt8} (ha : a ≤ 1) (hb : b ≤ 1) (ha0 : (a == 0) = false)
    (hb0 : (b == 0) = false) : a = b := by
  have h1 : a.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp ha
  have h2 : b.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hb
  have h3 : a.toNat ≠ 0 := fun h => by
    have : a = 0 := UInt8.toNat_inj.mp h
    rw [this] at ha0
    exact absurd ha0 (by decide)
  have h4 : b.toNat ≠ 0 := fun h => by
    have : b = 0 := UInt8.toNat_inj.mp h
    rw [this] at hb0
    exact absurd hb0 (by decide)
  exact UInt8.toNat_inj.mp (by omega)

/-- The slots that save behind a hit: those of before, and the producer. -/
theorem requestHit_saves (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window) (hsz : w.pc < s.hints.size) {k : Nat} {x : UInt8}
    (h : Saves (requestHit s pc g second w).hints k x) : Saves s.hints k x ∨ (w.pc = k ∧ x = w.xmm) := by
  obtain ⟨h0, h⟩ := h
  rcases h with h | h
  · by_cases hc : w.pc = k ∧ (w.g.winSlot == 0) = true
    · rw [(requestHit_save0 s pc g second w k).1 hc.1 hsz hc.2] at h
      exact .inr ⟨hc.1, h.symm⟩
    · rw [(requestHit_save0 s pc g second w k).2 hc] at h
      exact .inl ⟨h0, .inl h⟩
  · by_cases hc : w.pc = k ∧ (w.g.winSlot == 0) = false
    · rw [(requestHit_save1 s pc g second w k).1 hc.1 hsz hc.2] at h
      exact .inr ⟨hc.1, h.symm⟩
    · rw [(requestHit_save1 s pc g second w k).2 hc] at h
      exact .inl ⟨h0, .inr h⟩

theorem requestHit_live {ir : PackedIrProg} {Fw Fs B : Nat} {s : State} (h : Live ir Fw Fs B s)
    (pc : Nat) (g : WindowGuardPlan) (second : Bool) {w : Window} (hw : w ∈ s.wins)
    (hwpc : w.pc < Fs) : Live ir Fw Fs B (requestHit s pc g second w) := by
  have hsz : w.pc < s.hints.size := by rw [h.size]; exact h.pc_in w hw
  have s0a := fun k => (requestHit_save0 s pc g second w k).1
  have s0b := fun k => (requestHit_save0 s pc g second w k).2
  have s1a := fun k => (requestHit_save1 s pc g second w k).1
  have s1b := fun k => (requestHit_save1 s pc g second w k).2
  refine ⟨(requestHit_size s pc g second w).trans h.size, h.cursor, h.xmm, h.inj, h.event, h.guard,
    h.pc_lt, h.pc_in, h.uniq, ?_, ?_, ?_, ?_, h.path, ?_, h.evs, h.early⟩
  · intro k hk
    have hne : w.pc ≠ k := by omega
    rw [s0b k (fun hx => hne hx.1), s1b k (fun hx => hne hx.1)]
    exact h.fresh k hk
  · intro w' hw'
    by_cases hc : w.pc = w'.pc ∧ (w.g.winSlot == 0) = true
    · rw [s0a w'.pc hc.1 hsz hc.2]
      refine .inr ⟨fun hx => ?_, fun hc' => ?_⟩
      · rw [← h.inj w hw w' hw' hx]; exact hc.2
      · rw [h.uniq w hw w' hw' hc.1 (by rw [beq_iff_eq.mp hc.2, beq_iff_eq.mp hc'])]
    · rw [s0b w'.pc hc]
      exact h.sv0 w' hw'
  · intro w' hw'
    by_cases hc : w.pc = w'.pc ∧ (w.g.winSlot == 0) = false
    · rw [s1a w'.pc hc.1 hsz hc.2]
      refine .inr ⟨fun hx => ?_, fun hc' => ?_⟩
      · rw [← h.inj w hw w' hw' hx]; exact hc.2
      · rw [h.uniq w hw w' hw' hc.1
          (slot_one (h.guard w hw).1 (h.guard w' hw').1 hc.2 hc')]
    · rw [s1b w'.pc hc]
      exact h.sv1 w' hw'
  · intro k
    by_cases hk : w.pc = k
    · subst hk
      cases hc : (w.g.winSlot == 0)
      · rw [s0b w.pc (fun hx => by rw [hc] at hx; exact Bool.noConfusion hx.2), s1a w.pc rfl hsz hc]
        intro h0 _ heq
        rcases h.sv0 w hw with hz | hiff
        · exact h0 hz
        · have := hiff.mp heq
          rw [hc] at this
          exact Bool.noConfusion this
      · rw [s0a w.pc rfl hsz hc, s1b w.pc (fun hx => by rw [hc] at hx; exact Bool.noConfusion hx.2)]
        intro _ h1 heq
        rcases h.sv1 w hw with hz | hiff
        · exact h1 hz
        · have := hiff.mp heq.symm
          rw [hc] at this
          exact Bool.noConfusion this
    · rw [s0b k (fun hx => hk hx.1), s1b k (fun hx => hk hx.1)]
      exact h.ne k
  · intro w' hw' k hk
    rcases requestHit_saves s pc g second w hsz hk with hk | ⟨rfl, hx⟩
    · exact h.top w' hw' k hk
    · rw [h.inj w hw w' hw' hx.symm]; exact Nat.le_refl _

theorem requestMiss_live {ir : PackedIrProg} {Fw Fs : Nat} {s : State} (pc : Nat)
    (h : Live ir Fw Fs pc s) (g : WindowGuardPlan) (hg : g.winSlot ≤ 1 ∧ g.baseReg ≤ 10)
    (hpcF : pc < Fw) (hpcN : pc < ir.numSlots) (hFs : Fs ≤ pc)
    (hnew : ∀ w ∈ s.wins, w.pc = pc → w.g.winSlot ≠ g.winSlot) :
    Live ir Fw Fs pc (requestMiss s pc g) := by
  have hmem : ∀ w ∈ (requestMiss s pc g).wins,
      w = ⟨g, pc, s.cursor, s.events.size⟩ ∨ (w ∈ s.wins ∧ w.xmm ≠ s.cursor) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · have := List.mem_filter.mp hw
      exact .inr ⟨this.1, by simpa using this.2⟩
  refine ⟨h.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.fresh, ?_, ?_, h.ne, ?_, ?_, h.evs, ?_⟩
  · show 7 ≤ (if s.cursor == 12 then 7 else s.cursor + 1) ∧
      (if s.cursor == 12 then 7 else s.cursor + 1) ≤ 12
    rcases u8_cases_7_12 h.cursor.1 h.cursor.2 with hc | hc | hc | hc | hc | hc <;> rw [hc] <;> decide
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact h.cursor
    · exact h.xmm w hm
  · intro w hw w' hw' hx
    rcases hmem w hw with rfl | ⟨hm, hn⟩ <;> rcases hmem w' hw' with rfl | ⟨hm', hn'⟩
    · rfl
    · exact absurd hx.symm hn'
    · exact absurd hx hn
    · exact h.inj w hm w' hm' hx
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact Nat.le_refl _
    · exact h.event w hm
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact hg
    · exact h.guard w hm
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact hpcF
    · exact h.pc_lt w hm
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact hpcN
    · exact h.pc_in w hm
  · intro w hw w' hw' hp hs
    rcases hmem w hw with rfl | ⟨hm, hn⟩ <;> rcases hmem w' hw' with rfl | ⟨hm', hn'⟩
    · rfl
    · exact absurd hs.symm (hnew w' hm' hp.symm)
    · exact absurd hs (hnew w hm hp)
    · exact h.uniq w hm w' hm' hp hs
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact .inl (h.fresh pc hFs).1
    · exact h.sv0 w hm
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact .inl (h.fresh pc hFs).2
    · exact h.sv1 w hm
  · intro w hw
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact .refl pc
    · exact h.path w hm
  · intro w hw k hk
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · refine Nat.le_of_lt (Nat.lt_of_not_le fun hpk => ?_)
      obtain ⟨h1, h2⟩ := h.fresh k (Nat.le_trans hFs hpk)
      obtain ⟨h0, hk | hk⟩ := hk
      · exact h0 (hk.symm.trans h1)
      · exact h0 (hk.symm.trans h2)
    · exact h.top w hm k hk
  · intro w hw i hi
    rcases hmem w hw with rfl | ⟨hm, _⟩
    · exact (h.evs i hi).mono hFs
    · exact h.early w hm i hi

/-! ## 3. What later planner steps keep of a hint -/

/-- From `s` to `s'` the planner only added: a committed save slot keeps its register, marks
    stay, and the event log is extended. -/
structure Grow (s s' : State) : Prop where
  size : s'.hints.size = s.hints.size
  save0 : ∀ k, (hint s.hints k).save0 ≠ 0 → (hint s'.hints k).save0 = (hint s.hints k).save0
  save1 : ∀ k, (hint s.hints k).save1 ≠ 0 → (hint s'.hints k).save1 = (hint s.hints k).save1
  marked : ∀ e bit, Marked s.hints e bit → Marked s'.hints e bit
  ev_size : s.events.size ≤ s'.events.size
  ev_get : ∀ i, i < s.events.size → s'.events[i]! = s.events[i]!

theorem Grow.refl (s : State) : Grow s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, Nat.le_refl _, fun _ _ => rfl⟩

theorem Grow.trans {s s' s'' : State} (h1 : Grow s s') (h2 : Grow s' s'') : Grow s s'' :=
  ⟨h2.size.trans h1.size,
    fun k hk => by rw [h2.save0 k (by rw [h1.save0 k hk]; exact hk), h1.save0 k hk],
    fun k hk => by rw [h2.save1 k (by rw [h1.save1 k hk]; exact hk), h1.save1 k hk],
    fun e bit h => h2.marked e bit (h1.marked e bit h), Nat.le_trans h1.ev_size h2.ev_size,
    fun i hi => by rw [h2.ev_get i (Nat.lt_of_lt_of_le hi h1.ev_size), h1.ev_get i hi]⟩

/-- What is new from `s` to `s'`: windows at slots from `lo` on, and saves there or at the producer of a live window. -/
structure New (lo : Nat) (s s' : State) : Prop where
  wins : ∀ w ∈ s'.wins, w ∈ s.wins ∨ lo ≤ w.pc
  saves : ∀ k x, Saves s'.hints k x → Saves s.hints k x ∨ lo ≤ k ∨ ∃ w ∈ s.wins, w.pc = k ∧ w.xmm = x

theorem New.refl (lo : Nat) (s : State) : New lo s s := ⟨fun _ h => .inl h, fun _ _ h => .inl h⟩

theorem New.trans {lo lo' : Nat} {s s' s'' : State} (h1 : New lo s s') (h2 : New lo' s' s'') (hl : lo ≤ lo') : New lo s s'' := by
  refine ⟨fun w hw => ?_, fun k x hk => ?_⟩
  · rcases h2.wins w hw with h | h
    · exact h1.wins w h
    · exact .inr (Nat.le_trans hl h)
  · rcases h2.saves k x hk with h | h | ⟨w, hw, hp, hx⟩
    · exact h1.saves k x h
    · exact .inr (.inl (Nat.le_trans hl h))
    · rcases h1.wins w hw with h | h
      · exact .inr (.inr ⟨w, h, hp, hx⟩)
      · exact .inr (.inl (hp ▸ h))

theorem New.mono {lo lo' : Nat} {s s' : State} (h : New lo s s') (hl : lo' ≤ lo) : New lo' s s' := (New.refl lo' s).trans h hl

/-- `Grow`, and the consumer fields of every hint outside the slots `[lo, hi)` are unchanged. What is new is at slots from `lo` on, and a new
    event is not in front of the checks at `lo`. -/
structure Stable (lo hi : Nat) (s s' : State) : Prop where
  grow : Grow s s'
  uses : ∀ k, k < lo ∨ hi ≤ k → (hint s'.hints k).first = (hint s.hints k).first ∧
    (hint s'.hints k).second = (hint s.hints k).second
  new : New lo s s'
  events : ∀ i, s.events.size ≤ i → i < s'.events.size → ¬ Before s'.events[i]! lo

theorem Stable.refl (lo hi : Nat) (s : State) : Stable lo hi s s :=
  ⟨Grow.refl s, fun _ _ => ⟨rfl, rfl⟩, New.refl lo s, fun i h1 h2 => absurd h2 (Nat.not_lt_of_le h1)⟩

theorem Stable.trans {lo hi lo' hi' : Nat} {s s' s'' : State} (h1 : Stable lo hi s s')
    (h2 : Stable lo' hi' s' s'') (hl : lo ≤ lo') (hh : hi ≤ hi') : Stable lo hi' s s'' :=
  ⟨h1.grow.trans h2.grow, fun k hk => by
    have a := h2.uses k (by omega)
    have b := h1.uses k (by omega)
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩, h1.new.trans h2.new hl, fun i a b => by
    by_cases hi : i < s'.events.size
    · rw [h2.grow.ev_get i hi]; exact h1.events i a hi
    · exact fun h => h2.events i (Nat.le_of_not_lt hi) b (h.mono hl)⟩

theorem Stable.mono {lo hi lo' hi' : Nat} {s s' : State} (h : Stable lo hi s s') (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : Stable lo' hi' s s' :=
  ⟨h.grow, fun k hk => h.uses k (by omega), h.new.mono hl, fun i a b hb => h.events i a b (hb.mono hl)⟩

/-- The consumer field of the hint at `pc`: `second` for the second guard of a slice. -/
def useAt (p : Plan) (pc : Nat) (second : Bool) : Use :=
  if second then (hint p pc).second else (hint p pc).first

/-- **A window certificate.** The use `u` of the guard `g` at slot `pc` is backed by a producer
    slot `pc0` with guard `g0`:
    * `g0` covers `g`, and `u.delta` is the exact offset difference;
    * the producer hint commits the register `u.xmm` (one of `XMM7`..`XMM12`) in the save slot of
      `g0`'s window register;
    * only operations that keep a certificate for `g0` lie between `pc0` and `pc`;
    * the events `e0 .. e1` were recorded between the two, and every one of them is marked with the
      register's bit;
    * no slot between the two saves into the register, and no window that still may is between them;
    * the other events are in front of the producer's checks, or not in front of the consumer's. -/
def UseCert (ir : PackedIrProg) (s : State) (pc : Nat) (g : WindowGuardPlan) (u : Use) : Prop :=
  ∃ pc0 g0 e0 e1, covers g0 g = true ∧ u.delta = g.minOff - g0.minOff ∧
    (7 ≤ u.xmm ∧ u.xmm ≤ 12) ∧ (g0.winSlot ≤ 1 ∧ g0.baseReg ≤ 10) ∧
    (if g0.winSlot == 0 then (hint s.hints pc0).save0 else (hint s.hints pc0).save1) = u.xmm ∧
    pc0 < pc ∧ WinPath ir g0 pc0 pc ∧ e0 ≤ e1 ∧ e1 ≤ s.events.size ∧ e1 - e0 ≤ 32 ∧
    (∀ i, e0 ≤ i → i < e1 → s.events[i]!.pc < s.hints.size →
      Marked s.hints s.events[i]! (1 <<< u.xmm.toUInt16)) ∧
    (∀ k, Saves s.hints k u.xmm → k ≤ pc0 ∨ pc ≤ k) ∧ (∀ w ∈ s.wins, w.xmm = u.xmm → w.pc = pc0 ∨ pc ≤ w.pc) ∧
    (∀ i, i < e0 → Before s.events[i]! pc0) ∧ ∀ i, e1 ≤ i → i < s.events.size → ¬ Before s.events[i]! pc

theorem UseCert.grow {ir : PackedIrProg} {s s' : State} {pc : Nat} {g : WindowGuardPlan} {u : Use}
    {lo : Nat} (h : UseCert ir s pc g u) (hg : Grow s s') (hn : New lo s s')
    (hv : ∀ i, s.events.size ≤ i → i < s'.events.size → ¬ Before s'.events[i]! lo) (hl : pc ≤ lo) : UseCert ir s' pc g u := by
  obtain ⟨pc0, g0, e0, e1, hcov, hd, hx, hg0, hsave, hlt, hpath, he, he1, h32, hm, hk, hw, hb, ha⟩ := h
  have hne : u.xmm ≠ 0 := by
    intro h0
    rw [h0] at hx
    exact absurd hx.1 (by decide)
  refine ⟨pc0, g0, e0, e1, hcov, hd, hx, hg0, ?_, hlt, hpath, he,
    Nat.le_trans he1 hg.ev_size, h32, ?_, fun k h => ?_, fun w h hx => ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · by_cases hc : (g0.winSlot == 0) = true
    · rw [ite_pos' hc] at hsave
      rw [ite_pos' hc, hg.save0 pc0 (by rw [hsave]; exact hne)]
      exact hsave
    · rw [ite_neg' hc] at hsave
      rw [ite_neg' hc, hg.save1 pc0 (by rw [hsave]; exact hne)]
      exact hsave
  · intro i h1 h2 h3
    have hi : i < s.events.size := by omega
    rw [hg.ev_get i hi] at h3 ⊢
    rw [hg.size] at h3
    exact hg.marked _ _ (hm i h1 h2 h3)
  · rcases hn.saves k _ h with h | h | ⟨w, h1, h2, h3⟩
    · exact hk k h
    · exact .inr (Nat.le_trans hl h)
    · exact (hw w h1 h3).imp (fun h => Nat.le_of_eq (h2.symm.trans h)) fun h => h2 ▸ h
  · rcases hn.wins w h with h | h
    · exact hw w h hx
    · exact .inr (Nat.le_trans hl h)
  · rw [hg.ev_get i (by omega)]; exact hb i hi
  · by_cases hi : i < s.events.size
    · rw [hg.ev_get i hi]; exact ha i h1 hi
    · exact fun h => hv i (Nat.le_of_not_lt hi) h2 (h.mono hl)

/-- The consumer hint of the guard `g` at the slice head `pc`, when set, is a certificate. -/
def HeadCert (ir : PackedIrProg) (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) :
    Prop :=
  (useAt s.hints pc second).xmm ≠ 0 → UseCert ir s pc g (useAt s.hints pc second)

theorem useAt_stable {lo hi : Nat} {s s' : State} (h : Stable lo hi s s') {pc : Nat}
    (hpc : pc < lo ∨ hi ≤ pc) (second : Bool) :
    useAt s'.hints pc second = useAt s.hints pc second := by
  unfold useAt
  rw [(h.uses pc hpc).1, (h.uses pc hpc).2]

theorem HeadCert.stable {ir : PackedIrProg} {lo hi : Nat} {s s' : State} {pc : Nat}
    {g : WindowGuardPlan} {second : Bool} (hc : HeadCert ir s pc g second)
    (h : Stable lo hi s s') (hpc : pc < lo ∨ hi ≤ pc) (hl : pc ≤ lo) : HeadCert ir s' pc g second := by
  unfold HeadCert at *
  rw [useAt_stable h hpc]
  exact fun hne => (hc hne).grow h.grow h.new h.events hl

/-- **One `request`.** At a slice head `pc` whose hint carries no save slot yet, `request` keeps
    the live-window invariant, changes consumer fields at `pc` only, leaves the other guard's
    field alone, and either leaves this guard's field alone or issues a certificate for it. -/
theorem request_live {ir : PackedIrProg} {s : State} (pc : Nat) (h : Live ir (pc + 1) pc pc s)
    (g : WindowGuardPlan) (second : Bool) (hN : pc < ir.numSlots)
    (hnew : ∀ w ∈ s.wins, w.pc = pc → w.g.winSlot ≠ g.winSlot) :
    Live ir (pc + 1) pc pc (request s pc g second) ∧
    Stable pc (pc + 1) s (request s pc g second) ∧
    useAt (request s pc g second).hints pc (!second) = useAt s.hints pc (!second) ∧
    (useAt (request s pc g second).hints pc second = useAt s.hints pc second ∨
      UseCert ir (request s pc g second) pc g (useAt (request s pc g second).hints pc second)) ∧
    (∀ w ∈ (request s pc g second).wins, w ∈ s.wins ∨ (w.g = g ∧ w.pc = pc)) := by
  rcases request_cases s pc g second with he | ⟨hg, hgB, ⟨w, hw, he⟩ | he⟩
  · rw [he]
    exact ⟨h, Stable.refl _ _ s, rfl, .inl rfl, fun w hw => .inl hw⟩
  · have hwm := findWin_mem hw
    have hfind := List.find?_some hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hfind
    obtain ⟨⟨hne, hev⟩, hcov⟩ := hfind
    have hwlt : w.pc < pc := by
      have := h.pc_lt w hwm
      omega
    have hsz : w.pc < s.hints.size := by rw [h.size]; exact h.pc_in w hwm
    have hpcs : pc < s.hints.size := by rw [h.size]; exact hN
    obtain ⟨_, _, _, _, huse, hsave, hmark⟩ :=
      request_certificate s pc g second w hgB hw hpcs hsz
    have hev' : (request s pc g second).events = s.events := by rw [he]; rfl
    have hsz' : (request s pc g second).hints.size = s.hints.size := by
      rw [he]; exact requestHit_size ..
    refine ⟨by rw [he]; exact requestHit_live h pc g second hwm hwlt, ?_, ?_, .inr ?_,
      by rw [he]; exact fun w hw => .inl hw⟩
    · rw [he]
      refine ⟨⟨requestHit_size .., fun k hk => ?_, fun k hk => ?_,
        fun e bit hm => requestHit_marked s pc g second w hm, Nat.le_refl _, fun _ _ => rfl⟩,
        fun k hk => (requestHit_uses s pc g second w k).1 (by omega),
        ⟨fun _ h => .inl h, fun k x hk => (requestHit_saves s pc g second w hsz hk).imp id fun ⟨h1, h2⟩ => .inr ⟨w, hwm, h1, h2.symm⟩⟩,
        fun i h1 h2 => absurd h2 (Nat.not_lt_of_le h1)⟩
      · by_cases hc : w.pc = k ∧ (w.g.winSlot == 0) = true
        · obtain ⟨rfl, hc2⟩ := hc
          rw [(requestHit_save0 s pc g second w w.pc).1 rfl hsz hc2]
          rcases h.sv0 w hwm with hz | hiff
          · exact absurd hz hk
          · exact (hiff.mpr hc2).symm
        · exact (requestHit_save0 s pc g second w k).2 hc
      · by_cases hc : w.pc = k ∧ (w.g.winSlot == 0) = false
        · obtain ⟨rfl, hc2⟩ := hc
          rw [(requestHit_save1 s pc g second w w.pc).1 rfl hsz hc2]
          rcases h.sv1 w hwm with hz | hiff
          · exact absurd hz hk
          · exact (hiff.mpr hc2).symm
        · exact (requestHit_save1 s pc g second w k).2 hc
    · rw [he]
      cases second
      · exact (requestHit_uses s pc g false w pc).2.2 rfl
      · exact (requestHit_uses s pc g true w pc).2.1 rfl
    · unfold UseCert
      rw [show useAt (request s pc g second).hints pc second =
        (⟨w.xmm, g.minOff - w.g.minOff⟩ : Use) from huse]
      exact ⟨w.pc, w.g, w.event, s.events.size, hcov, rfl, h.xmm w hwm, h.guard w hwm, hsave,
        hwlt, h.path w hwm, h.event w hwm, by rw [hev']; exact Nat.le_refl _, hev,
        fun i h1 h2 h3 => by
          rw [hev'] at h3 ⊢
          rw [hsz'] at h3
          exact hmark i h1 h2 h3,
        fun k hk => by
          rw [he] at hk
          rcases requestHit_saves s pc g second w hsz hk with hk | ⟨h1, -⟩
          · exact .inl (h.top w hwm k hk)
          · exact .inl (Nat.le_of_eq h1.symm),
        fun w' hw' hx => by
          rw [he] at hw'
          exact .inl (by rw [h.inj w' hw' w hwm hx]),
        fun i hi => by rw [hev']; exact h.early w hwm i hi,
        fun i h1 h2 => absurd (hev' ▸ h2) (Nat.not_lt_of_le h1)⟩
  · rw [he]
    refine ⟨requestMiss_live pc h g hg (Nat.lt_succ_self pc) hN (Nat.le_refl _) hnew,
      ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hm => hm, Nat.le_refl _, fun _ _ => rfl⟩,
        fun _ _ => ⟨rfl, rfl⟩, ⟨fun w hw => ?_, fun _ _ h => .inl h⟩, fun i h1 h2 => absurd h2 (Nat.not_lt_of_le h1)⟩, rfl, .inl rfl, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (Nat.le_refl _)
      · exact .inl (List.mem_filter.mp hw).1
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (List.mem_filter.mp hw).1

/-! ## 4. Steps that do not touch the window fields -/

/-- Two hint tables that differ only in frame mirrors. -/
def SameWin (p q : Plan) : Prop :=
  q.size = p.size ∧ ∀ k, (hint q k).first = (hint p k).first ∧
    (hint q k).second = (hint p k).second ∧ (hint q k).save0 = (hint p k).save0 ∧
    (hint q k).save1 = (hint p k).save1 ∧ (hint q k).incoming = (hint p k).incoming ∧
    (hint q k).invalidate = (hint p k).invalidate

theorem SameWin.refl (p : Plan) : SameWin p p := ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem SameWin.trans {p q r : Plan} (h1 : SameWin p q) (h2 : SameWin q r) : SameWin p r :=
  ⟨h2.1.trans h1.1, fun k => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.2 k
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.2 k
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

theorem SameWin.marked {p q : Plan} (h : SameWin p q) {e : Event} {bit : UInt16}
    (hm : Marked p e bit) : Marked q e bit := by
  unfold Marked at *
  rw [(h.2 _).2.2.2.2.1, (h.2 _).2.2.2.2.2]
  exact hm

theorem SameWin.saves {p q : Plan} (h : SameWin p q) {k : Nat} {x : UInt8} (hs : Saves q k x) : Saves p k x := by
  unfold Saves at *
  rwa [(h.2 k).2.2.1, (h.2 k).2.2.2.1] at hs

theorem setFrame_sameWin (p : Plan) (k : Nat) (x : UInt8) : SameWin p (setFrame p k x) := by
  refine ⟨array_set_bang_size _ _ _, fun j => ?_⟩
  unfold setFrame
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem repairStep_sameWin (blk : MachBlock) (f : Frame) (p : Plan) (j : Nat) :
    SameWin p (repairStep blk f p j) := by
  refine ⟨repairStep_size blk f p j, fun k => ?_⟩
  unfold repairStep
  split
  · split
    · rw [hint_set!]
      split
      · rename_i h; rw [getElem!_eq_hint, h.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `forward` writes frame mirrors and repair lists only. -/
theorem forward_sameWin (p : Plan) (blk : MachBlock) (si pc : Nat) (f : Frame) :
    SameWin p (forward p blk si pc f) := by
  rw [forward_eq]
  exact foldl_preserve (repairStep blk f) (fun q => SameWin p q) _
    (fun b a _ hb => hb.trans (repairStep_sameWin blk f b a)) _
    ((setFrame_sameWin p f.pc f.xmm).trans (setFrame_sameWin _ pc f.xmm))

theorem scanStep_same (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) :
    (scanStep ir blk si x).1.wins = x.1.wins ∧ (scanStep ir blk si x).1.events = x.1.events ∧
    (scanStep ir blk si x).1.cursor = x.1.cursor ∧
    SameWin x.1.hints (scanStep ir blk si x).1.hints := by
  rcases scanStep_state ir blk si x with h | ⟨dst, off, frames', _, _, _, h⟩
  · rw [h]
    exact ⟨rfl, rfl, rfl, SameWin.refl _⟩
  · rw [h]
    unfold forwardAll
    exact foldl_preserve _ (fun (s : State) => s.wins = x.1.wins ∧ s.events = x.1.events ∧
        s.cursor = x.1.cursor ∧ SameWin x.1.hints s.hints) frames'
      (fun s f _ hs => by
        split
        · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans (forward_sameWin _ _ _ _ _)⟩
        · exact hs) _ ⟨rfl, rfl, rfl, SameWin.refl _⟩

theorem or_and_zero {a b c : UInt16} (h : (a ||| b) &&& c = 0) : a &&& c = 0 ∧ b &&& c = 0 := by
  have h' : (a.toBitVec ||| b.toBitVec) &&& c.toBitVec = 0#16 := by
    have := congrArg UInt16.toBitVec h
    simpa using this
  rw [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff] at h'
  exact ⟨UInt16.eq_of_toBitVec_eq (by simpa using h'.1),
    UInt16.eq_of_toBitVec_eq (by simpa using h'.2)⟩

theorem ffff_and (c : UInt16) : (0xffff : UInt16) &&& c = c := by
  apply UInt16.eq_of_toBitVec_eq
  show (BitVec.allOnes 16) &&& c.toBitVec = c.toBitVec
  exact BitVec.allOnes_and

theorem defs_keep {defs wr bit : UInt16} (h : (defs ||| wr) &&& bit = 0) :
    defs &&& bit = 0 ∧ (wr &&& bit == 0 && true) = true :=
  ⟨(or_and_zero h).1, by rw [Bool.and_true]; exact beq_iff_eq.mpr (or_and_zero h).2⟩

/-- A window whose base register is not in the scan's definition mask after an operation was
    not in it before, and the operation keeps its certificate. -/
theorem scanStep_defs (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan)
    (g : WindowGuardPlan) (hg : g.baseReg ≤ 10)
    (h : (scanStep ir blk si x).2.2.2.1 &&& IrOpView.regBit g.baseReg = 0) :
    x.2.2.2.1 &&& IrOpView.regBit g.baseReg = 0 ∧
      winKeptOp g (ir.getSlot x.2.2.2.2) = true := by
  have h10 : g.baseReg.toNat ≤ 10 := UInt8.le_iff_toNat_le.mp hg
  have hbit : IrOpView.regBit g.baseReg ≠ 0 := LoopSuperblock.regBit_ne_zero (Nat.lt_succ_of_le h10)
  have ender : (0xffff : UInt16) &&& IrOpView.regBit g.baseReg = 0 → False := fun h0 =>
    hbit (by rw [ffff_and] at h0; exact h0)
  obtain ⟨s, frames, fx, defs, pc⟩ := x
  unfold scanStep at h
  dsimp only at h ⊢
  generalize ir.getSlot pc = op at h ⊢
  unfold winKeptOp
  cases op
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    cases kind <;> exact defs_keep h
  case fastFrameStoreReg w src off =>
    dsimp only at h
    split at h <;> exact defs_keep h
  case fastFrameLoad w dst off =>
    cases w <;> first | exact defs_keep h | (dsimp only at h; split at h <;> exact defs_keep h)
  all_goals first | exact (ender h).elim | exact defs_keep h

theorem scan_live (ir : PackedIrProg) (blk : MachBlock) (si E n : Nat) (x0 : Scan)
    (hp : ∀ w ∈ x0.1.wins, w.g.baseReg ≤ 10 → WinPath ir w.g w.pc x0.2.2.2.2) :
    (scanFuel (scanStop E) (scanStep ir blk si) n x0).1.wins = x0.1.wins ∧
    (scanFuel (scanStop E) (scanStep ir blk si) n x0).1.events = x0.1.events ∧
    (scanFuel (scanStop E) (scanStep ir blk si) n x0).1.cursor = x0.1.cursor ∧
    SameWin x0.1.hints (scanFuel (scanStop E) (scanStep ir blk si) n x0).1.hints ∧
    ∀ w ∈ x0.1.wins, w.g.baseReg ≤ 10 →
      (scanFuel (scanStop E) (scanStep ir blk si) n x0).2.2.2.1 &&&
        IrOpView.regBit w.g.baseReg = 0 →
      WinPath ir w.g w.pc (scanFuel (scanStop E) (scanStep ir blk si) n x0).2.2.2.2 := by
  refine scanFuel_inv _ _
    (fun (y : Scan) => y.1.wins = x0.1.wins ∧ y.1.events = x0.1.events ∧
      y.1.cursor = x0.1.cursor ∧ SameWin x0.1.hints y.1.hints ∧
      ∀ w ∈ x0.1.wins, w.g.baseReg ≤ 10 → y.2.2.2.1 &&& IrOpView.regBit w.g.baseReg = 0 →
        WinPath ir w.g w.pc y.2.2.2.2)
    (fun y hy _ => ?_) n x0 ⟨rfl, rfl, rfl, SameWin.refl _, fun w hw hb _ => hp w hw hb⟩
  obtain ⟨h1, h2, h3, h4⟩ := scanStep_same ir blk si y
  refine ⟨h1.trans hy.1, h2.trans hy.2.1, h3.trans hy.2.2.1, hy.2.2.2.1.trans h4,
    fun w hw hb hd => ?_⟩
  obtain ⟨hd0, hk⟩ := scanStep_defs ir blk si y w.g hb hd
  rw [scanStep_pc]
  exact (hy.2.2.2.2 w hw hb hd0).snoc hk

/-! ## 5. One slice -/

theorem Stable.of_sameWin {s s' : State} (hh : SameWin s.hints s'.hints)
    (he : s.events.size ≤ s'.events.size)
    (hg : ∀ i, i < s.events.size → s'.events[i]! = s.events[i]!) (hw : ∀ w ∈ s'.wins, w ∈ s.wins) (lo hi : Nat)
    (hv : ∀ i, s.events.size ≤ i → i < s'.events.size → ¬ Before s'.events[i]! lo) :
    Stable lo hi s s' :=
  ⟨⟨hh.1, fun k _ => (hh.2 k).2.2.1, fun k _ => (hh.2 k).2.2.2.1, fun _ _ hm => hh.marked hm,
    he, hg⟩, fun k _ => ⟨(hh.2 k).1, (hh.2 k).2.1⟩, ⟨fun w h => .inl (hw w h), fun _ _ h => .inl (hh.saves h)⟩, hv⟩

/-- The same hints up to frame mirrors, a sublist of the windows, an extended event log. -/
theorem Live.transport {ir : PackedIrProg} {Fw Fs B B' : Nat} {s s' : State}
    (h : Live ir Fw Fs B s) (hh : SameWin s.hints s'.hints) (hw : ∀ w ∈ s'.wins, w ∈ s.wins)
    (he : s.events.size ≤ s'.events.size) (hc : s'.cursor = s.cursor)
    (hg : ∀ i, i < s.events.size → s'.events[i]! = s.events[i]!) (hv : ∀ i, i < s'.events.size → Before s'.events[i]! Fs)
    (hp : ∀ w ∈ s'.wins, WinPath ir w.g w.pc B') : Live ir Fw Fs B' s' := by
  have f := hh.2
  refine ⟨hh.1.trans h.size, by rw [hc]; exact h.cursor, fun w m => h.xmm w (hw w m),
    fun w m w' m' => h.inj w (hw w m) w' (hw w' m'),
    fun w m => Nat.le_trans (h.event w (hw w m)) he, fun w m => h.guard w (hw w m),
    fun w m => h.pc_lt w (hw w m), fun w m => h.pc_in w (hw w m),
    fun w m w' m' => h.uniq w (hw w m) w' (hw w' m'), ?_, ?_, ?_, ?_, hp,
    fun w m k hk => h.top w (hw w m) k (hh.saves hk), hv,
    fun w m i hi => by rw [hg i (Nat.lt_of_lt_of_le hi (h.event w (hw w m)))]; exact h.early w (hw w m) i hi⟩
  · intro k hk
    rw [(f k).2.2.1, (f k).2.2.2.1]
    exact h.fresh k hk
  · intro w m
    rw [(f w.pc).2.2.1]
    exact h.sv0 w (hw w m)
  · intro w m
    rw [(f w.pc).2.2.2.1]
    exact h.sv1 w (hw w m)
  · intro k
    rw [(f k).2.2.1, (f k).2.2.2.1]
    exact h.ne k

/-- `t` is `r` with some windows dropped and at most the event `e` pushed. -/
def After (e : Event) (r t : State) : Prop :=
  t.hints = r.hints ∧ (∀ w ∈ t.wins, w ∈ r.wins) ∧ t.cursor = r.cursor ∧
    (t.events = r.events ∨ t.events = r.events.push e)

theorem After.refl (e : Event) (r : State) : After e r r := ⟨rfl, fun _ h => h, rfl, .inl rfl⟩

section After
variable {e : Event} {r t : State}

theorem After.ev_size (h : After e r t) : r.events.size ≤ t.events.size := by
  rcases h.2.2.2 with he | he
  · rw [he]; exact Nat.le_refl _
  · rw [he, Array.size_push]; exact Nat.le_succ _

theorem After.ev_get (h : After e r t) (i : Nat) (hi : i < r.events.size) :
    t.events[i]! = r.events[i]! := by
  rcases h.2.2.2 with he | he
  · rw [he]
  · rw [he, push_getElem!_lt _ _ hi]

theorem After.ev_new (h : After e r t) (i : Nat) (h1 : r.events.size ≤ i) (h2 : i < t.events.size) : t.events[i]! = e := by
  rcases h.2.2.2 with he | he
  · rw [he] at h2; omega
  · rw [he, Array.size_push] at h2
    obtain rfl : i = r.events.size := by omega
    rw [he, push_getElem!_eq]

theorem After.sameWin (h : After e r t) : SameWin r.hints t.hints := by
  rw [h.1]; exact SameWin.refl _

theorem After.stable (h : After e r t) (lo hi : Nat) (he : ¬ Before e lo) : Stable lo hi r t :=
  Stable.of_sameWin h.sameWin h.ev_size h.ev_get h.2.1 lo hi fun i h1 h2 => by rw [h.ev_new i h1 h2]; exact he

/-- A step of that kind keeps every certificate. -/
theorem HeadCert.after {ir : PackedIrProg} {pc : Nat} {g : WindowGuardPlan} {second : Bool} (hc : HeadCert ir r pc g second)
    (h : After e r t) (he : ¬ Before e pc) : HeadCert ir t pc g second :=
  hc.stable (h.stable pc pc he) (.inr (Nat.le_refl _)) (Nat.le_refl _)

theorem After.live {ir : PackedIrProg} {Fw Fs B B' : Nat} (h : After e r t)
    (hL : Live ir Fw Fs B r) (he : Before e Fs) (hp : ∀ w ∈ t.wins, WinPath ir w.g w.pc B') : Live ir Fw Fs B' t :=
  hL.transport h.sameWin h.2.1 h.ev_size h.2.2.1 h.ev_get (fun i hi => by
    by_cases h1 : i < r.events.size
    · rw [h.ev_get i h1]; exact hL.evs i h1
    · rw [h.ev_new i (Nat.le_of_not_lt h1) hi]; exact he) hp

end After

theorem sliceHead_plain (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State)
    (hk : sl.kind = .plain) : sliceHead ir blk sl s = s := by
  unfold sliceHead
  rw [hk]

theorem sliceHead_g1 (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State)
    (g : WindowGuardPlan) (hk : sl.kind = .guarded1 g) :
    After ⟨sl.startPc.toNat, false⟩ (request s sl.startPc.toNat g false) (sliceHead ir blk sl s) := by
  unfold sliceHead pushReplay
  rw [hk]
  dsimp only
  repeat' split
  all_goals first
    | exact After.refl _ _
    | exact ⟨rfl, fun _ h => h, rfl, .inr rfl⟩
    | exact ⟨rfl, fun _ h => (List.mem_filter.mp h).1, rfl, .inl rfl⟩
    | exact ⟨rfl, fun _ h => (List.mem_filter.mp h).1, rfl, .inr rfl⟩

theorem sliceHead_g2 (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State)
    (a b : WindowGuardPlan) (hk : sl.kind = .guarded2 a b) :
    After ⟨sl.startPc.toNat, false⟩ (request (request s sl.startPc.toNat a false) sl.startPc.toNat b true)
      (sliceHead ir blk sl s) := by
  unfold sliceHead pushReplay
  rw [hk]
  exact ⟨rfl, fun _ h => h, rfl, .inr rfl⟩

/-- The guard `g` is the first (`second = false`) or second guard of a slice of this kind. -/
def SliceGuard : SliceKind → WindowGuardPlan → Bool → Prop
  | .plain, _, _ => False
  | .guarded1 a, g, second => g = a ∧ second = false
  | .guarded2 a b, g, second => (g = a ∧ second = false) ∨ (g = b ∧ second = true)

/-- Event `e` was recorded. -/
def Logged (s : State) (e : Event) : Prop := ∃ i, i < s.events.size ∧ s.events[i]! = e

theorem Logged.grow {s s' : State} {e : Event} (h : Logged s e) (hg : Grow s s') : Logged s' e := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, Nat.lt_of_lt_of_le h1 hg.ev_size, by rw [hg.ev_get i h1]; exact h2⟩

/-- **A slice whose checks may fail onto a replay is in the event log**: every slice with two checks, and one with a single check unless it probes for
    one access that ends the slice and faults by itself. -/
def HeadLogged (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State) : Prop :=
  match sl.kind with
  | .plain => True
  | .guarded1 g => ((hint s.hints sl.startPc.toNat).first.xmm != 0 || (sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g)) = true →
      Logged s ⟨sl.startPc.toNat, false⟩
  | .guarded2 _ _ => Logged s ⟨sl.startPc.toNat, false⟩

theorem HeadLogged.stable {ir : PackedIrProg} {blk : MachBlock} {sl : MachSlice} {lo hi : Nat} {s s' : State} (h : HeadLogged ir blk sl s)
    (hs : Stable lo hi s s') (hpc : sl.startPc.toNat < lo ∨ hi ≤ sl.startPc.toNat) : HeadLogged ir blk sl s' := by
  unfold HeadLogged at *
  split at h
  · trivial
  · rw [(hs.uses _ hpc).1]; exact fun hr => (h hr).grow hs.grow
  · exact h.grow hs.grow

theorem logged_push (s : State) (k : Nat) : Logged (pushReplay s k) ⟨k, false⟩ :=
  ⟨s.events.size, by unfold pushReplay; rw [Array.size_push]; exact Nat.lt_succ_self _, push_getElem!_eq _ _⟩

theorem sliceHead_logged (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State) : HeadLogged ir blk sl (sliceHead ir blk sl s) := by
  unfold HeadLogged sliceHead
  cases hk : sl.kind with
  | plain => trivial
  | guarded2 a b => exact logged_push _ _
  | guarded1 g =>
    dsimp only
    generalize (if (g.writable && (request s sl.startPc.toNat g false).hints[sl.startPc.toNat]!.first.xmm == 0) = true then
      { request s sl.startPc.toNat g false with
        wins := (request s sl.startPc.toNat g false).wins.filter (·.pc == sl.startPc.toNat) } else request s sl.startPc.toNat g false) = s2
    by_cases hc : (s2.hints[sl.startPc.toNat]!.first.xmm != 0 || (sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g)) = true
    · rw [ite_pos' hc]; exact fun _ => logged_push _ _
    · rw [ite_neg' hc]
      intro hr
      rw [← getElem!_eq_hint] at hr
      exact absurd hr hc

/-- **One slice head.** -/
theorem sliceHead_live {ir : PackedIrProg} (blk : MachBlock) (sl : MachSlice) {s : State}
    (h : Live ir sl.startPc.toNat sl.startPc.toNat sl.startPc.toNat s)
    (hu : (hint s.hints sl.startPc.toNat).first.xmm = 0 ∧
      (hint s.hints sl.startPc.toNat).second.xmm = 0)
    (hN : sl.startPc.toNat < ir.numSlots)
    (hg2 : ∀ a b, sl.kind = .guarded2 a b → a.winSlot ≠ b.winSlot) :
    Live ir (sl.startPc.toNat + 1) (sl.startPc.toNat + 1) sl.startPc.toNat (sliceHead ir blk sl s) ∧
    Stable sl.startPc.toNat (sl.startPc.toNat + 1) s (sliceHead ir blk sl s) ∧
    ∀ g second, SliceGuard sl.kind g second →
      HeadCert ir (sliceHead ir blk sl s) sl.startPc.toNat g second := by
  have h' : Live ir (sl.startPc.toNat + 1) sl.startPc.toNat sl.startPc.toNat s :=
    h.mono (Nat.le_succ _) (Nat.le_refl _)
  have hnew0 : ∀ (g : WindowGuardPlan), ∀ w ∈ s.wins, w.pc = sl.startPc.toNat →
      w.g.winSlot ≠ g.winSlot :=
    fun _ w hw hp => absurd hp (Nat.ne_of_lt (h.pc_lt w hw))
  have own : ¬ Before ⟨sl.startPc.toNat, false⟩ sl.startPc.toNat := fun h => by
    rcases h with h | ⟨-, h⟩
    · exact Nat.lt_irrefl _ h
    · cases h
  have own' : Before ⟨sl.startPc.toNat, false⟩ (sl.startPc.toNat + 1) := .inl (Nat.lt_succ_self _)
  rcases hk : sl.kind with _ | g | ⟨a, b⟩
  · rw [sliceHead_plain ir blk sl s hk]
    exact ⟨h'.mono (Nat.le_refl _) (Nat.le_succ _), Stable.refl _ _ s, fun _ _ hsg => hsg.elim⟩
  · obtain ⟨hL, hS, _, hc, _⟩ := request_live sl.startPc.toNat h' g false hN (hnew0 g)
    have hA := sliceHead_g1 ir blk sl s g hk
    have hcert : HeadCert ir (request s sl.startPc.toNat g false) sl.startPc.toNat g false := by
      intro hne
      rcases hc with he | hc
      · rw [he] at hne
        exact absurd hu.1 hne
      · exact hc
    refine ⟨hA.live (hL.mono (Nat.le_refl _) (Nat.le_succ _)) own' (fun w m => hL.path w (hA.2.1 w m)),
      hS.trans (hA.stable _ _ own) (Nat.le_refl _) (Nat.le_refl _), fun g' second hsg => ?_⟩
    obtain ⟨rfl, rfl⟩ := hsg
    exact hcert.after hA own
  · obtain ⟨hL1, hS1, ho1, hc1, hw1⟩ := request_live sl.startPc.toNat h' a false hN (hnew0 a)
    have hnew1 : ∀ w ∈ (request s sl.startPc.toNat a false).wins, w.pc = sl.startPc.toNat →
        w.g.winSlot ≠ b.winSlot := by
      intro w hw hp
      rcases hw1 w hw with hm | ⟨hg, _⟩
      · exact absurd hp (Nat.ne_of_lt (h.pc_lt w hm))
      · rw [hg]; exact hg2 a b hk
    obtain ⟨hL2, hS2, ho2, hc2, _⟩ :=
      request_live sl.startPc.toNat hL1 b true hN hnew1
    have hA := sliceHead_g2 ir blk sl s a b hk
    have ho2' : useAt (request (request s sl.startPc.toNat a false) sl.startPc.toNat b true).hints
        sl.startPc.toNat false = useAt (request s sl.startPc.toNat a false).hints sl.startPc.toNat false :=
      ho2
    have ho1' : useAt (request s sl.startPc.toNat a false).hints sl.startPc.toNat true =
        useAt s.hints sl.startPc.toNat true := ho1
    have hcertA : HeadCert ir (request (request s sl.startPc.toNat a false) sl.startPc.toNat b true)
        sl.startPc.toNat a false := by
      intro hne
      rw [ho2'] at hne ⊢
      rcases hc1 with he | hc
      · rw [he] at hne
        exact absurd hu.1 hne
      · exact hc.grow hS2.grow hS2.new hS2.events (Nat.le_refl _)
    have hcertB : HeadCert ir (request (request s sl.startPc.toNat a false) sl.startPc.toNat b true)
        sl.startPc.toNat b true := by
      intro hne
      rcases hc2 with he | hc
      · rw [he, ho1'] at hne
        exact absurd hu.2 hne
      · exact hc
    refine ⟨hA.live (hL2.mono (Nat.le_refl _) (Nat.le_succ _)) own' (fun w m => hL2.path w (hA.2.1 w m)),
      ((hS1.trans hS2 (Nat.le_refl _) (Nat.le_refl _)).trans (hA.stable _ _ own) (Nat.le_refl _)
        (Nat.le_refl _)), fun g' second hsg => ?_⟩
    rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcertA.after hA own
    · exact hcertB.after hA own

/-- **One slice.** After the head and the scan of a slice, the invariant holds at the slice
    end, consumer fields changed at the slice head only, and the head's certificates stand. -/
theorem sliceStep_live {ir : PackedIrProg} (blk : MachBlock) (si : Nat)
    (x : State × List Frame × UInt8)
    (hst : (sliceOf blk si).startPc.toNat < (sliceOf blk si).endPc.toNat)
    (hal : Strides ir (sliceOf blk si).startPc.toNat (sliceOf blk si).endPc.toNat)
    (hN : (sliceOf blk si).startPc.toNat < ir.numSlots)
    (hg2 : ∀ a b, (sliceOf blk si).kind = .guarded2 a b → a.winSlot ≠ b.winSlot)
    (h : Live ir (sliceOf blk si).startPc.toNat (sliceOf blk si).startPc.toNat
      (sliceOf blk si).startPc.toNat x.1)
    (hu : (hint x.1.hints (sliceOf blk si).startPc.toNat).first.xmm = 0 ∧
      (hint x.1.hints (sliceOf blk si).startPc.toNat).second.xmm = 0) :
    Live ir (sliceOf blk si).endPc.toNat (sliceOf blk si).endPc.toNat (sliceOf blk si).endPc.toNat
      (sliceStep ir blk x si).1 ∧
    Stable (sliceOf blk si).startPc.toNat ((sliceOf blk si).startPc.toNat + 1) x.1
      (sliceStep ir blk x si).1 ∧
    (∀ g second, SliceGuard (sliceOf blk si).kind g second →
      HeadCert ir (sliceStep ir blk x si).1 (sliceOf blk si).startPc.toNat g second) ∧
    HeadLogged ir blk (sliceOf blk si) (sliceStep ir blk x si).1 := by
  obtain ⟨hL, hS, hC⟩ := sliceHead_live blk (sliceOf blk si) h hu hN hg2
  unfold sliceStep
  dsimp only
  generalize hr : scanFuel _ _ _ _ = r
  have hscan : r.1.wins = (sliceHead ir blk (sliceOf blk si) x.1).wins ∧
      r.1.events = (sliceHead ir blk (sliceOf blk si) x.1).events ∧
      r.1.cursor = (sliceHead ir blk (sliceOf blk si) x.1).cursor ∧
      SameWin (sliceHead ir blk (sliceOf blk si) x.1).hints r.1.hints ∧
      ∀ w ∈ (sliceHead ir blk (sliceOf blk si) x.1).wins, w.g.baseReg ≤ 10 →
        r.2.2.2.1 &&& IrOpView.regBit w.g.baseReg = 0 → WinPath ir w.g w.pc r.2.2.2.2 := by
    rw [← hr]
    exact scan_live ir blk si _ _
      _ (fun w hw _ => hL.path w hw)
  have hpc : r.2.2.2.2 = (sliceOf blk si).endPc.toNat := by
    rw [← hr]
    exact scanFuel_pc ir blk si _ _ _ hal (Nat.le_refl _)
  obtain ⟨hw, he, hc, hsw, hp⟩ := hscan
  have key : ∀ t : State, t.hints = r.1.hints →
      (∀ w ∈ t.wins, w ∈ r.1.wins ∧ r.2.2.2.1 &&& IrOpView.regBit w.g.baseReg = 0) →
      t.events = r.1.events → t.cursor = r.1.cursor →
      Live ir (sliceOf blk si).endPc.toNat (sliceOf blk si).endPc.toNat
        (sliceOf blk si).endPc.toNat t ∧
      Stable (sliceOf blk si).startPc.toNat ((sliceOf blk si).startPc.toNat + 1) x.1 t ∧
      (∀ g second, SliceGuard (sliceOf blk si).kind g second →
        HeadCert ir t (sliceOf blk si).startPc.toNat g second) ∧ HeadLogged ir blk (sliceOf blk si) t := by
    intro t ht hwt het hct
    have hsw' : SameWin (sliceHead ir blk (sliceOf blk si) x.1).hints t.hints := by
      rw [ht]; exact hsw
    have hmem : ∀ w ∈ t.wins, w ∈ (sliceHead ir blk (sliceOf blk si) x.1).wins :=
      fun w m => by rw [← hw]; exact (hwt w m).1
    have hes : (sliceHead ir blk (sliceOf blk si) x.1).events.size ≤ t.events.size := by
      rw [het, he]; exact Nat.le_refl _
    have heg : ∀ i, i < (sliceHead ir blk (sliceOf blk si) x.1).events.size →
        t.events[i]! = (sliceHead ir blk (sliceOf blk si) x.1).events[i]! :=
      fun i _ => by rw [het, he]
    have hst' : ∀ lo hi, Stable lo hi (sliceHead ir blk (sliceOf blk si) x.1) t :=
      fun lo hi => Stable.of_sameWin hsw' hes heg hmem lo hi fun i h1 h2 => by rw [het, he] at h2; omega
    have hev : ∀ i, i < t.events.size → Before t.events[i]! ((sliceOf blk si).startPc.toNat + 1) := fun i hi => by
      rw [het, he] at hi ⊢; exact hL.evs i hi
    refine ⟨(hL.transport hsw' hmem hes (by rw [hct, hc]) heg hev (fun w m => ?_)).mono (by omega) (by omega),
      hS.trans (hst' _ _) (Nat.le_refl _) (Nat.le_refl _),
      fun g second hsg => (hC g second hsg).stable (hst' _ _) (.inr (Nat.le_refl _)) (Nat.le_refl _),
      (sliceHead_logged ir blk (sliceOf blk si) x.1).stable (hst' (sliceOf blk si).startPc.toNat (sliceOf blk si).startPc.toNat) (.inr (Nat.le_refl _))⟩
    have := hp w (hmem w m) (hL.guard w (hmem w m)).2 (hwt w m).2
    rw [hpc] at this
    exact this
  split
  · refine key _ rfl (fun w m => ?_) rfl rfl
    have := List.mem_filter.mp m
    exact ⟨this.1, by simpa using this.2⟩
  · rename_i hz
    have hz' : r.2.2.2.1 = 0 := by simpa using hz
    exact key _ rfl (fun w m => ⟨m, by rw [hz']; simp⟩) rfl rfl

#trjitt_verify_axioms request_live
#trjitt_verify_axioms scanStep_defs
#trjitt_verify_axioms sliceStep_live

/-! ## 6. One block -/

/-- Slot at which slice `si` of `blk` starts; the block end past the last slice. -/
def boundary (blk : MachBlock) (si : Nat) : Nat :=
  if si < max 1 blk.slices.size then (sliceOf blk si).startPc.toNat else blk.endPc.toNat

/-- What `X64Xmm.block` needs of a block: chained non-empty slices from the block start to the
    block end, inside the program, and two different window registers in a two-guard slice. -/
structure BlockOk (ir : PackedIrProg) (blk : MachBlock) : Prop where
  chained : SlicesChained ir blk
  nonempty : ∀ si, si < max 1 blk.slices.size →
    (sliceOf blk si).startPc.toNat < (sliceOf blk si).endPc.toNat
  first : (sliceOf blk 0).startPc = blk.startPc
  last : (sliceOf blk (max 1 blk.slices.size - 1)).endPc = blk.endPc
  slice_le : ∀ si, si < max 1 blk.slices.size → (sliceOf blk si).endPc.toNat ≤ blk.endPc.toNat
  bound : blk.endPc.toNat ≤ ir.numSlots
  guards : ∀ si a b, si < max 1 blk.slices.size → (sliceOf blk si).kind = .guarded2 a b →
    a.winSlot ≠ b.winSlot

theorem BlockOk.lt {ir : PackedIrProg} {blk : MachBlock} (h : BlockOk ir blk) :
    blk.startPc.toNat < blk.endPc.toNat := by
  have h0 : 0 < max 1 blk.slices.size := by omega
  have h1 := h.nonempty 0 h0
  have h2 := h.slice_le 0 h0
  rw [h.first] at h1
  omega

theorem BlockOk.next {ir : PackedIrProg} {blk : MachBlock} (h : BlockOk ir blk) (si : Nat)
    (hsi : si < max 1 blk.slices.size) : (sliceOf blk si).endPc.toNat = boundary blk (si + 1) := by
  unfold boundary
  by_cases hn : si + 1 < max 1 blk.slices.size
  · rw [ite_pos' hn, h.chained.chained si (by omega)]
  · rw [ite_neg' hn]
    have hs : si = max 1 blk.slices.size - 1 := by omega
    rw [hs, h.last]

/-- No consumer field is set at or above slot `F`. -/
def UsesFresh (F : Nat) (s : State) : Prop :=
  ∀ k, F ≤ k → (hint s.hints k).first.xmm = 0 ∧ (hint s.hints k).second.xmm = 0

theorem UsesFresh.stable {F F' lo hi : Nat} {s s' : State} (h : UsesFresh F s)
    (hs : Stable lo hi s s') (hF : F ≤ F') (hh : hi ≤ F') : UsesFresh F' s' := by
  intro k hk
  rw [(hs.uses k (.inr (by omega))).1, (hs.uses k (.inr (by omega))).2]
  exact h k (by omega)

theorem UsesFresh.after {F F' : Nat} {e : Event} {s s' : State} (h : UsesFresh F s) (hA : After e s s') (hF : F ≤ F') : UsesFresh F' s' := by
  intro k hk
  rw [hA.1]
  exact h k (Nat.le_trans hF hk)

/-- Every consumer hint of the block's slice heads, when set, is a certificate. -/
def BlockCerts (ir : PackedIrProg) (blk : MachBlock) (s : State) : Prop :=
  ∀ si, si < max 1 blk.slices.size →
    (∀ g second, SliceGuard (sliceOf blk si).kind g second →
      HeadCert ir s (sliceOf blk si).startPc.toNat g second) ∧ HeadLogged ir blk (sliceOf blk si) s

/-- **One block.** -/
theorem block_live {ir : PackedIrProg} (blk : MachBlock) (hok : BlockOk ir blk) {s : State}
    (h : Live ir blk.startPc.toNat blk.startPc.toNat blk.startPc.toNat s)
    (hu : UsesFresh blk.startPc.toNat s) :
    Live ir blk.endPc.toNat blk.endPc.toNat blk.endPc.toNat (block ir blk s) ∧
    Stable blk.startPc.toNat blk.endPc.toNat s (block ir blk s) ∧
    UsesFresh blk.endPc.toNat (block ir blk s) ∧ BlockCerts ir blk (block ir blk s) := by
  rw [block_eq]
  have hb0 : boundary blk 0 = blk.startPc.toNat := by
    unfold boundary
    rw [ite_pos' (by omega : 0 < max 1 blk.slices.size), hok.first]
  have hbN : boundary blk (max 1 blk.slices.size) = blk.endPc.toNat := by
    unfold boundary
    rw [ite_neg' (Nat.lt_irrefl _)]
  have key := foldl_range_inv (sliceStep ir blk)
    (fun i (x : State × List Frame × UInt8) =>
      Live ir (boundary blk i) (boundary blk i) (boundary blk i) x.1 ∧
      Stable blk.startPc.toNat (boundary blk i) s x.1 ∧
      UsesFresh (boundary blk i) x.1 ∧ blk.startPc.toNat ≤ boundary blk i ∧
      ∀ sj, sj < i → (sliceOf blk sj).startPc.toNat < boundary blk i ∧
        (∀ g second, SliceGuard (sliceOf blk sj).kind g second →
          HeadCert ir x.1 (sliceOf blk sj).startPc.toNat g second) ∧ HeadLogged ir blk (sliceOf blk sj) x.1)
    (max 1 blk.slices.size) 0 (s, [], 13) ?_ ?_
  · simp only [Nat.zero_add, hbN] at key
    obtain ⟨k1, k2, k3, _, k5⟩ := key
    exact ⟨k1, k2, k3, fun si hsi => (k5 si hsi).2⟩
  · dsimp only
    rw [hb0]
    exact ⟨h, Stable.refl _ _ s, hu, Nat.le_refl _, fun sj hsj => absurd hsj (Nat.not_lt_zero _)⟩
  · intro i x _ hi ⟨hL, hS, hU, hle, hC⟩
    have hi' : i < max 1 blk.slices.size := by omega
    have hbi : boundary blk i = (sliceOf blk i).startPc.toNat := by
      unfold boundary
      rw [ite_pos' hi']
    have hnx := hok.next i hi'
    have hlt := hok.nonempty i hi'
    rw [hbi] at hL hS hU hle hC
    have hN : (sliceOf blk i).startPc.toNat < ir.numSlots := by
      have h1 := hok.slice_le i hi'
      have h2 := hok.bound
      omega
    obtain ⟨hL', hS', hC'⟩ := sliceStep_live blk i x hlt (hok.chained.aligned i hi') hN
      (fun a b => hok.guards i a b hi') hL (hU _ (Nat.le_refl _))
    rw [← hnx]
    refine ⟨hL', (hS.trans hS' hle (Nat.le_succ _)).mono (Nat.le_refl _) (by omega),
      hU.stable hS' (by omega) (by omega), by omega, fun sj hsj => ?_⟩
    by_cases hlast : sj = i
    · subst hlast
      exact ⟨hlt, hC'⟩
    · obtain ⟨c1, c2⟩ := hC sj (by omega)
      exact ⟨by omega, fun g second hsg => (c2.1 g second hsg).stable hS' (.inl c1) (Nat.le_of_lt c1), c2.2.stable hS' (.inl c1)⟩

/-! ## 7. The whole plan -/

/-- The end of the block before block `i`. -/
def frontier (getBlock : Nat → MachBlock) (i : Nat) : Nat :=
  if i = 0 then 0 else (getBlock (i - 1)).endPc.toNat

/-- What `X64Xmm.plan` needs of its block list: every block is `BlockOk`, and the blocks are
    ordered and disjoint, so no slot is scanned twice. -/
structure PlanOk (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) : Prop where
  block : ∀ i, i < n → BlockOk ir (getBlock i)
  ordered : ∀ i j, i < j → j < n → (getBlock i).endPc.toNat ≤ (getBlock j).startPc.toNat

theorem PlanOk.frontier_le {ir : PackedIrProg} {n : Nat} {getBlock : Nat → MachBlock}
    (h : PlanOk ir n getBlock) {i : Nat} (hi : i < n) :
    frontier getBlock i ≤ (getBlock i).startPc.toNat := by
  unfold frontier
  by_cases h0 : i = 0
  · rw [ite_pos' h0]; exact Nat.zero_le _
  · rw [ite_neg' h0]; exact h.ordered (i - 1) i (by omega) hi

theorem frontier_succ (getBlock : Nat → MachBlock) (i : Nat) :
    frontier getBlock (i + 1) = (getBlock i).endPc.toNat := by
  unfold frontier
  rw [ite_neg' (Nat.succ_ne_zero i), Nat.add_sub_cancel]

theorem PlanOk.end_le_frontier {ir : PackedIrProg} {n : Nat} {getBlock : Nat → MachBlock}
    (h : PlanOk ir n getBlock) {j i : Nat} (hj : j < i) (hi : i ≤ n) :
    (getBlock j).endPc.toNat ≤ frontier getBlock i := by
  unfold frontier
  rw [ite_neg' (by omega : ¬ i = 0)]
  by_cases hji : j = i - 1
  · rw [hji]; exact Nat.le_refl _
  · have h1 := h.ordered j (i - 1) (by omega) (by omega)
    have h2 := (h.block (i - 1) (by omega)).lt
    omega

/-- The state `plan` hands to `block`: certificates survive physical fallthrough only, and a
    block entered with live windows is an event. -/
def enterState (s : State) (prevEnd : UInt32) (b : MachBlock) : State :=
  enterBlock (if prevEnd != b.startPc then { s with wins := [] } else s) b

theorem enterState_after (s : State) (prevEnd : UInt32) (b : MachBlock) :
    After ⟨b.startPc.toNat, true⟩ s (enterState s prevEnd b) ∧
    ((prevEnd != b.startPc) = true → (enterState s prevEnd b).wins = []) ∧
    (¬(prevEnd != b.startPc) = true → (enterState s prevEnd b).wins = s.wins) := by
  unfold enterState enterBlock
  by_cases hne : (prevEnd != b.startPc) = true
  · rw [ite_pos' hne]
    refine ⟨?_, fun _ => ?_, fun h => absurd hne h⟩
    · split
      · exact ⟨rfl, fun _ m => absurd m List.not_mem_nil, rfl, .inr rfl⟩
      · exact ⟨rfl, fun _ m => absurd m List.not_mem_nil, rfl, .inl rfl⟩
    · split <;> rfl
  · rw [ite_neg' hne]
    refine ⟨?_, fun h => absurd h hne, fun _ => ?_⟩
    · split
      · exact ⟨rfl, fun _ h => h, rfl, .inr rfl⟩
      · exact After.refl _ s
    · split <;> rfl

theorem enterState_live {ir : PackedIrProg} {F : Nat} {s : State} {prevEnd : UInt32}
    (b : MachBlock) (h : Live ir F F prevEnd.toNat s) (hF : F ≤ b.startPc.toNat) :
    Live ir b.startPc.toNat b.startPc.toNat b.startPc.toNat (enterState s prevEnd b) := by
  obtain ⟨hA, hclr, hkeep⟩ := enterState_after s prevEnd b
  refine hA.live (h.mono hF hF) (.inr ⟨rfl, rfl⟩) (fun w m => ?_)
  by_cases hne : (prevEnd != b.startPc) = true
  · rw [hclr hne] at m
    exact absurd m List.not_mem_nil
  · rw [hkeep hne] at m
    have heq : prevEnd = b.startPc := by simpa using hne
    rw [← heq]
    exact h.path w m

/-- The planner state after the last block; its `hints` are the plan. -/
def planState (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) : State :=
  ((List.range' 0 n).foldl (planStep ir n getBlock edges) (planInit ir n getBlock)).1

theorem planState_hints (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) :
    (planState ir n getBlock edges).hints = plan ir n getBlock edges :=
  (plan_eq ir n getBlock edges).symm

/-- **The live-window invariant holds through `plan`**, and every scanned block's consumer hints
    are certificates in the final state. -/
theorem plan_live (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) :
    (∃ B, Live ir (frontier getBlock n) (frontier getBlock n) B (planState ir n getBlock edges)) ∧
    ∀ j, j < n → planSkips ir n getBlock edges j (getBlock j) = false →
      BlockCerts ir (getBlock j) (planState ir n getBlock edges) := by
  unfold planState
  have key := foldl_range_inv (planStep ir n getBlock edges)
    (fun i (x : State × UInt32 × Option MachBlock) =>
      Live ir (frontier getBlock i) (frontier getBlock i) x.2.1.toNat x.1 ∧
      UsesFresh (frontier getBlock i) x.1 ∧ (i < n → x.2.2 = some (getBlock i)) ∧
      ∀ j, j < i → planSkips ir n getBlock edges j (getBlock j) = false →
        BlockCerts ir (getBlock j) x.1)
    n 0 (planInit ir n getBlock) ?_ ?_
  · simp only [Nat.zero_add] at key
    exact ⟨⟨_, key.1⟩, key.2.2.2⟩
  · refine ⟨⟨Array.size_replicate ..,
      (by decide : (7 : UInt8) ≤ 7 ∧ (7 : UInt8) ≤ 12), fun _ m => absurd m List.not_mem_nil,
      fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil,
      fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil,
      fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil, ?_,
      fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil, ?_,
      fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil,
      fun _ m => absurd m (Nat.not_lt_zero _), fun _ m => absurd m List.not_mem_nil⟩, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · intro k _
      show (hint (Array.replicate ir.numSlots {}) k).save0 = 0 ∧
        (hint (Array.replicate ir.numSlots {}) k).save1 = 0
      rw [hint_replicate]
      exact ⟨rfl, rfl⟩
    · intro k h0
      exact absurd (by
        show (hint (Array.replicate ir.numSlots {}) k).save0 = 0
        rw [hint_replicate]) h0
    · intro k _
      show (hint (Array.replicate ir.numSlots {}) k).first.xmm = 0 ∧
        (hint (Array.replicate ir.numSlots {}) k).second.xmm = 0
      rw [hint_replicate]
      exact ⟨rfl, rfl⟩
    · intro h0
      unfold planInit
      simp [h0]
  · intro i x _ hi ⟨hL, hU, hcur, hC⟩
    have hi' : i < n := by omega
    have ok := hok.block i hi'
    have hfr := hok.frontier_le hi'
    have hlt := ok.lt
    have hthird : i + 1 < n →
        (if i + 1 < n then some (getBlock (i + 1)) else none) = some (getBlock (i + 1)) :=
      fun h => by simp [h]
    rw [frontier_succ]
    unfold planStep
    dsimp only
    rw [hcur hi']
    dsimp only [Option.getD]
    split
    · rename_i hskip
      have hA : After ⟨frontier getBlock i, false⟩ x.1 { x.1 with wins := [] } :=
        ⟨rfl, fun _ m => absurd m List.not_mem_nil, rfl, .inl rfl⟩
      have hL0 : Live ir (frontier getBlock i) (frontier getBlock i) (getBlock i).endPc.toNat { x.1 with wins := [] } :=
        hL.transport (SameWin.refl _) (fun _ m => absurd m List.not_mem_nil) (Nat.le_refl _) rfl (fun _ _ => rfl) hL.evs
          (fun _ m => absurd m List.not_mem_nil)
      refine ⟨hL0.mono (by omega) (by omega),
        hU.after hA (by omega), hthird, fun j hj hns => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [hns] at hskip
        exact Bool.noConfusion hskip
      · have hg : Grow x.1 { x.1 with wins := [] } := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, Nat.le_refl _, fun _ _ => rfl⟩
        refine fun si hsi => ⟨fun g second hsg => ?_, (hC j (by omega) hns si hsi).2⟩
        exact fun hne => ((hC j (by omega) hns si hsi).1 g second hsg hne).grow hg
            ⟨fun _ m => absurd m List.not_mem_nil, fun _ _ h => .inl h⟩ (fun i h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (Nat.le_refl _)
    · have hE := enterState_live (getBlock i) hL hfr
      obtain ⟨hA, _, _⟩ := enterState_after x.1 x.2.1 (getBlock i)
      have hU' : UsesFresh (getBlock i).startPc.toNat (enterState x.1 x.2.1 (getBlock i)) :=
        hU.after hA hfr
      obtain ⟨b1, b2, b3, b4⟩ := block_live (getBlock i) ok hE hU'
      refine ⟨b1, b3, hthird, fun j hj hns => ?_⟩
      by_cases hji : j = i
      · subst hji
        exact b4
      · intro si hsi
        have hjlt : j < i := by omega
        have okj := hok.block j (by omega)
        have h1 := okj.nonempty si hsi
        have h2 := okj.slice_le si hsi
        have h3 := hok.end_le_frontier hjlt (by omega : i ≤ n)
        have door : ¬ Before ⟨(getBlock i).startPc.toNat, true⟩ (sliceOf (getBlock j) si).startPc.toNat := fun h => by
          rcases h with h | ⟨h, -⟩
          · exact absurd h (Nat.not_lt_of_le (by show _ ≤ (getBlock i).startPc.toNat; omega))
          · exact absurd h (Nat.ne_of_gt (by show _ < (getBlock i).startPc.toNat; omega))
        obtain ⟨c1, c2⟩ := hC j hjlt hns si hsi
        exact ⟨fun g second hsg => ((c1 g second hsg).after hA door).stable b2 (.inl (by omega)) (by omega),
          (c2.stable (hA.stable _ _ door) (.inr (Nat.le_refl _))).stable b2 (.inl (by omega))⟩

/-- **The two committed save slots of a hint of `plan` are different registers.** -/
theorem plan_save_ne (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) (pc : Nat) :
    (hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
    (hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
    (hint (plan ir n getBlock edges) pc).save0 ≠ (hint (plan ir n getBlock edges) pc).save1 := by
  obtain ⟨⟨B, hL⟩, _⟩ := plan_live ir n getBlock edges hok
  rw [← planState_hints]
  exact hL.ne pc

/-- **Certificates of the final plan.** For a scanned block `i`, a slice `si` of it and a guard
    `g` of that slice, the consumer field of the final hint at the slice head, when set, is a
    certificate: see `UseCert`. -/
theorem plan_use_certificate (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) (i : Nat) (hi : i < n)
    (hscan : planSkips ir n getBlock edges i (getBlock i) = false) (si : Nat)
    (hsi : si < max 1 (getBlock i).slices.size) (g : WindowGuardPlan) (second : Bool)
    (hsg : SliceGuard (sliceOf (getBlock i) si).kind g second) :
    HeadCert ir (planState ir n getBlock edges) (sliceOf (getBlock i) si).startPc.toNat g second :=
  ((plan_live ir n getBlock edges hok).2 i hi hscan si hsi).1 g second hsg

/-- **Every slice that may replay is in the log of the final plan.** -/
theorem plan_logged (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) (i : Nat) (hi : i < n)
    (hscan : planSkips ir n getBlock edges i (getBlock i) = false) (si : Nat)
    (hsi : si < max 1 (getBlock i).slices.size) :
    HeadLogged ir (getBlock i) (sliceOf (getBlock i) si) (planState ir n getBlock edges) :=
  ((plan_live ir n getBlock edges hok).2 i hi hscan si hsi).2

/-- **A replay between a pointer's save and its use clears the register.** -/
theorem UseCert.replayed {ir : PackedIrProg} {s : State} {pc : Nat} {g : WindowGuardPlan} {u : Use} (h : UseCert ir s pc g u) :
    ∃ pc0 g0, covers g0 g = true ∧ u.delta = g.minOff - g0.minOff ∧ pc0 < pc ∧ WinPath ir g0 pc0 pc ∧
      (∀ k, k < s.hints.size → Logged s ⟨k, false⟩ → pc0 ≤ k → k < pc → HasBits (hint s.hints k).invalidate (1 <<< u.xmm.toUInt16)) ∧
      ∀ k, k < s.hints.size → Logged s ⟨k, true⟩ → pc0 < k → k ≤ pc → HasBits (hint s.hints k).incoming (1 <<< u.xmm.toUInt16) := by
  obtain ⟨pc0, g0, e0, e1, hcov, hd, -, -, -, hlt, hpath, -, -, -, hm, -, -, hb, ha⟩ := h
  have at_ : ∀ e, e.pc < s.hints.size → Logged s e → ¬ Before e pc0 → Before e pc → Marked s.hints e (1 <<< u.xmm.toUInt16) := by
    rintro e hk ⟨i, h1, rfl⟩ h2 h3
    exact hm i (Nat.le_of_not_lt fun h => h2 (hb i h)) (Nat.lt_of_not_le fun h => ha i h h1 h3) hk
  refine ⟨pc0, g0, hcov, hd, hlt, hpath, fun k hk hl h1 h2 => ?_, fun k hk hl h1 h2 => ?_⟩
  · refine at_ _ hk hl (fun h => ?_) (.inl h2)
    rcases h with h | ⟨-, h⟩
    · exact absurd h (Nat.not_lt_of_le h1)
    · cases h
  · refine at_ _ hk hl (fun h => ?_) ?_
    · rcases h with h | ⟨h, -⟩
      · exact absurd h (Nat.not_lt_of_le (Nat.le_of_lt h1))
      · exact absurd h (Nat.ne_of_gt h1)
    · rcases Nat.lt_or_eq_of_le h2 with h | h
      · exact .inl h
      · exact .inr ⟨h, rfl⟩

#trjitt_verify_axioms plan_logged
#trjitt_verify_axioms UseCert.replayed
#trjitt_verify_axioms block_live
#trjitt_verify_axioms plan_live
#trjitt_verify_axioms plan_save_ne
#trjitt_verify_axioms plan_use_certificate

/-! ## 8. The production block list, and the emitted save -/

/-- **The blocks `layout` hands to `X64Xmm.plan` satisfy `PlanOk`** in program order, given that every planned
    block ends on an operation boundary and that the two guards of every two-guard slice use
    different window registers. -/
theorem ofPlan_planOk (ir : PackedIrProg) (cfg : CfgSummary) (hnat : cfg.rpoOrder = #[]) (hwf : PackedIrWf ir)
    (hsize : ir.numSlots < 2 ^ 32)
    (hal : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, Strides ir b.startPc.toNat b.endPc.toNat)
    (hg : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ sl ∈ b.slices.toList,
      ∀ x y, sl.kind = .guarded2 x y → x.winSlot ≠ y.winSlot) :
    PlanOk ir (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size
      (X64Stream.ofPlan (buildMachPlan ir cfg)).block := by
  have hsz := ofPlan_headers_size (buildMachPlan ir cfg)
  refine ⟨fun i hi => ?_, fun i j hij hj => ofPlan_blocks_ordered ir cfg hnat hsize hij hj⟩
  rw [hsz] at hi
  have hmem : (buildMachPlan ir cfg).blocks[i]! ∈ (buildMachPlan ir cfg).blocks.toList := by
    rw [getElem!_pos _ i hi]
    exact Array.getElem_mem_toList hi
  have hbs := buildMachPlan_blockSlices ir cfg _ hmem
  obtain ⟨c1, c2, c3, c4, c5⟩ := localBlock_slices hbs (hal _ hmem)
  rw [ofPlan_block _ i hi]
  refine ⟨c1, fun si hsi => (c4 si hsi).1, c2, c3, fun si hsi => (c4 si hsi).2, ?_,
    fun si x y hsi hk => ?_⟩
  · exact ((buildMachPlan_wf ir cfg hwf hsize).blocks_cov _ hmem).2.1
  · obtain ⟨x', y', hsi', hk', e1, e2⟩ := c5 si x y hsi hk
    rw [e1, e2]
    refine hg _ hmem ((buildMachPlan ir cfg).blocks[i]!.slices[si]!) ?_ x' y' hk'
    rw [getElem!_pos _ si hsi']
    exact Array.getElem_mem_toList hsi'

/-- `PlanOk` holds of the one-block test program of `forwardOps_chained`. -/
theorem forwardOps_planOk :
    PlanOk (frameTestIr forwardOps) 1 (fun _ => frameTestBlock forwardOps) := by
  have hs : ∀ si, sliceOf (frameTestBlock forwardOps) si = ⟨0, 4, 0, 4, .plain⟩ := fun _ => rfl
  refine ⟨fun _ _ => ⟨forwardOps_chained, fun si _ => ?_, ?_, ?_, fun si _ => ?_, ?_,
    fun si a b _ hk => ?_⟩, fun i j hij hj => by omega⟩
  · rw [hs]; decide
  · rw [hs]; rfl
  · rw [hs]; rfl
  · rw [hs]; decide
  · decide +kernel
  · rw [hs] at hk
    cases hk

section Emitted

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

/-- **`saveWindows` on a hint of `plan`**: each committed slot holds its window register
    afterwards, the general-purpose registers are unchanged, and so is every other XMM
    register. -/
theorem plan_afterSaveWindows (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) (pc : Nat)
    (s : ZellicX86.State) :
    ((hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s)
        (xreg (hint (plan ir n getBlock edges) pc).save0) = s.cpu.gpr.get x64Win0) ∧
    ((hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s)
        (xreg (hint (plan ir n getBlock edges) pc).save1) = s.cpu.gpr.get x64Win1) ∧
    (afterSaveWindows (hint (plan ir n getBlock edges) pc) s).cpu.gpr = s.cpu.gpr ∧
    (∀ y : Fin 16, ((hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
        y ≠ xreg (hint (plan ir n getBlock edges) pc).save0) →
      ((hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
        y ≠ xreg (hint (plan ir n getBlock edges) pc).save1) →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s) y = xmmLo s y) :=
  plan_afterSaveWindows_spec ir n getBlock edges pc s (plan_save_ne ir n getBlock edges hok pc)

end Emitted

#trjitt_verify_axioms ofPlan_planOk
#trjitt_verify_axioms forwardOps_planOk
#trjitt_verify_axioms plan_afterSaveWindows

/-! ## 9. Frame mirrors: producer and consumer name the same register -/

/-- `FrameJustified`, and the store of a forwarded load carries the load's register. -/
def FrameAgree (ir : PackedIrProg) (p : Plan) : Prop :=
  ∀ pc', (hint p pc').frame ≠ 0 →
    (∃ src off, ir.getSlot pc' = .fastFrameStoreReg .b8 src off ∧ src < 10) ∨
    (∃ dst off pc0 src, ir.getSlot pc' = .fastFrameLoad .b8 dst off ∧ dst < 10 ∧
      ir.getSlot pc0 = .fastFrameStoreReg .b8 src off ∧ src < 10 ∧
      KeptPath ir off (pc0 + 1) pc' ∧ (hint p pc0).frame = (hint p pc').frame)

theorem FrameAgree.justified {ir : PackedIrProg} {p : Plan} (h : FrameAgree ir p) :
    FrameJustified ir p := by
  intro k hk
  rcases h k hk with hs | ⟨dst, off, pc0, src, h1, h2, h3, h4, h5, _⟩
  · exact .inl hs
  · exact .inr ⟨dst, off, pc0, src, h1, h2, h3, h4, h5⟩

theorem FrameAgree.congr {ir : PackedIrProg} {p q : Plan} (h : FrameAgree ir p)
    (hq : ∀ k, (hint q k).frame = (hint p k).frame) : FrameAgree ir q := by
  intro k hk
  rw [hq k] at hk
  rcases h k hk with hs | ⟨dst, off, pc0, src, h1, h2, h3, h4, h5, h6⟩
  · exact .inl hs
  · exact .inr ⟨dst, off, pc0, src, h1, h2, h3, h4, h5, by rw [hq, hq]; exact h6⟩

/-- Every live mirror was allocated at an earlier slot of its own, whose hint carries no
    register yet or the mirror's. -/
def FramesOk (p : Plan) (frames : List Frame) (pc : Nat) : Prop :=
  (∀ f ∈ frames, f.pc < pc ∧ ((hint p f.pc).frame = 0 ∨ (hint p f.pc).frame = f.xmm)) ∧
  (∀ f ∈ frames, ∀ f' ∈ frames, f.pc = f'.pc → f = f')

theorem forward_agree {ir : PackedIrProg} {p : Plan} {blk : MachBlock} {si pc : Nat} {f : Frame}
    {dst : Reg} {off : Int16} (hA : FrameAgree ir p)
    (hf : (∃ src, ir.getSlot f.pc = .fastFrameStoreReg .b8 src f.off ∧ src < 10) ∧
      KeptPath ir f.off (f.pc + 1) pc)
    (hload : ir.getSlot pc = .fastFrameLoad .b8 dst off) (hd : dst < 10) (hoff : f.off = off)
    (hfp : (hint p f.pc).frame = 0 ∨ (hint p f.pc).frame = f.xmm) (hlt : f.pc < pc) :
    FrameAgree ir (forward p blk si pc f) := by
  intro k hk
  obtain ⟨src, hs, hsl⟩ := hf.1
  have hfr := fun j => forward_frame p blk si pc f j
  by_cases hc : (k = f.pc ∨ k = pc) ∧ k < p.size
  · obtain ⟨hor, hksz⟩ := hc
    rcases hor with e | e
    · exact .inl ⟨src, f.off, by rw [e]; exact hs, hsl⟩
    · have hc' : (f.pc = f.pc ∨ f.pc = pc) ∧ f.pc < p.size := ⟨.inl rfl, by omega⟩
      have hck : (k = f.pc ∨ k = pc) ∧ k < p.size := ⟨.inr e, hksz⟩
      refine .inr ⟨dst, off, f.pc, src, by rw [e]; exact hload, hd, by rw [← hoff]; exact hs, hsl,
        by rw [e, ← hoff]; exact hf.2, ?_⟩
      rw [hfr f.pc, hfr k, ite_pos' hc', ite_pos' hck]
  · rw [hfr, ite_neg' hc] at hk
    rcases hA k hk with h1 | ⟨dst', off', pc0, src', h1, h2, h3, h4, h5, h6⟩
    · exact .inl h1
    · refine .inr ⟨dst', off', pc0, src', h1, h2, h3, h4, h5, ?_⟩
      rw [hfr k, ite_neg' hc, hfr pc0]
      by_cases hc0 : (pc0 = f.pc ∨ pc0 = pc) ∧ pc0 < p.size
      · rw [ite_pos' hc0]
        rcases hc0.1 with e | e
        · rw [e] at h6
          rcases hfp with hz | hx
          · rw [hz] at h6
            exact absurd h6.symm hk
          · rw [← h6, hx]
        · rw [e, hload] at h3
          cases h3
      · rw [ite_neg' hc0]
        exact h6

theorem forwardAll_agree {ir : PackedIrProg} (blk : MachBlock) (si pc : Nat) (off : Int16)
    (frames frames' : List Frame) (s : State) {dst : Reg}
    (hload : ir.getSlot pc = .fastFrameLoad .b8 dst off) (hd : dst < 10)
    (hsub : ∀ f ∈ frames', f ∈ frames) (hA : FrameAgree ir s.hints)
    (hF : FramesInv ir frames pc) (hO : FramesOk s.hints frames pc)
    (hfresh : ∀ k, pc < k → (hint s.hints k).frame = 0) :
    FrameAgree ir (forwardAll blk si pc off frames' s).hints ∧
    FramesOk (forwardAll blk si pc off frames' s).hints frames pc ∧
    ∀ k, pc < k → (hint (forwardAll blk si pc off frames' s).hints k).frame = 0 := by
  unfold forwardAll
  refine foldl_preserve _ (fun (t : State) => FrameAgree ir t.hints ∧ FramesOk t.hints frames pc ∧
    ∀ k, pc < k → (hint t.hints k).frame = 0) frames' ?_ s ⟨hA, hO, hfresh⟩
  intro t f hf ⟨tA, tO, tF⟩
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have hfm := hsub f hf
    have hfr := fun j => forward_frame t.hints blk si pc f j
    refine ⟨forward_agree tA (hF f hfm) hload hd hc.1 (tO.1 f hfm).2 (tO.1 f hfm).1,
      ⟨fun f' hf' => ⟨(tO.1 f' hf').1, ?_⟩, tO.2⟩, fun k hk => ?_⟩
    · show (hint (forward t.hints blk si pc f) f'.pc).frame = 0 ∨
        (hint (forward t.hints blk si pc f) f'.pc).frame = f'.xmm
      rw [hfr]
      by_cases hc' : (f'.pc = f.pc ∨ f'.pc = pc) ∧ f'.pc < t.hints.size
      · rw [ite_pos' hc']
        rcases hc'.1 with e | e
        · right
          rw [tO.2 f' hf' f hfm e]
        · have := (tO.1 f' hf').1
          omega
      · rw [ite_neg' hc']
        exact (tO.1 f' hf').2
    · show (hint (forward t.hints blk si pc f) k).frame = 0
      rw [hfr, ite_neg']
      · exact tF k hk
      · rintro ⟨e | e, _⟩
        · have := (tO.1 f hfm).1
          omega
        · omega
  · exact ⟨tA, tO, tF⟩

/-- The frame part of a scan: hints agree, mirrors are justified and own their slots, and no
    slot from the scan position on carries a frame register. -/
def FScan (ir : PackedIrProg) (x : Scan) : Prop :=
  FrameAgree ir x.1.hints ∧ FramesInv ir x.2.1 x.2.2.2.2 ∧ FramesOk x.1.hints x.2.1 x.2.2.2.2 ∧
    ∀ k, x.2.2.2.2 ≤ k → (hint x.1.hints k).frame = 0

theorem scanStep_fscan (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan)
    (h : FScan ir x) : FScan ir (scanStep ir blk si x) := by
  obtain ⟨hA, hF, hO, hfr⟩ := h
  have hFI := (scanStep_justified ir blk si x hA.justified hF).2
  have hpos := (ir.getSlot x.2.2.2.2).slotStride_pos
  have hst : FrameAgree ir (scanStep ir blk si x).1.hints ∧
      FramesOk (scanStep ir blk si x).1.hints x.2.1 x.2.2.2.2 ∧
      (∀ k, x.2.2.2.2 < k → (hint (scanStep ir blk si x).1.hints k).frame = 0) ∧
      ((hint (scanStep ir blk si x).1.hints x.2.2.2.2).frame ≠ 0 →
        ∃ dst off, ir.getSlot x.2.2.2.2 = .fastFrameLoad .b8 dst off) := by
    rcases scanStep_state ir blk si x with h | ⟨dst, off, frames', hload, hd, hsub, h⟩
    · rw [h]
      exact ⟨hA, hO, fun k hk => hfr k (Nat.le_of_lt hk),
        fun hne => absurd (hfr _ (Nat.le_refl _)) hne⟩
    · rw [h]
      obtain ⟨a, b, c⟩ := forwardAll_agree blk si x.2.2.2.2 off x.2.1 frames' x.1 hload hd hsub hA
        hF hO (fun k hk => hfr k (Nat.le_of_lt hk))
      exact ⟨a, b, c, fun _ => ⟨dst, off, hload⟩⟩
  obtain ⟨sA, sO, sF, sL⟩ := hst
  refine ⟨sA, hFI, ⟨fun f hf => ?_, fun f hf f' hf' hpc => ?_⟩,
    fun k hk => sF k (by rw [scanStep_pc] at hk; omega)⟩
  · rw [scanStep_pc]
    rcases scanStep_frames_mem ir blk si x f hf with ⟨hm, _⟩ | ⟨src, hs, _, hp, _, _⟩
    · exact ⟨by have := (sO.1 f hm).1; omega, (sO.1 f hm).2⟩
    · refine ⟨by omega, .inl ?_⟩
      rw [hp]
      apply Classical.byContradiction
      intro hne
      obtain ⟨d, o, hl⟩ := sL hne
      rw [hl] at hs
      cases hs
  · rcases scanStep_frames_mem ir blk si x f hf with ⟨hm, _⟩ | ⟨src, hs, _, hp, hx, hsl⟩ <;>
      rcases scanStep_frames_mem ir blk si x f' hf' with ⟨hm', _⟩ | ⟨src', hs', _, hp', hx', hsl'⟩
    · exact sO.2 f hm f' hm' hpc
    · have := (sO.1 f hm).1
      omega
    · have := (sO.1 f' hm').1
      omega
    · have e := hs.symm.trans hs'
      injection e with _ _ e3
      obtain ⟨o, xm, p, sl⟩ := f
      obtain ⟨o', xm', p', sl'⟩ := f'
      simp only [Frame.mk.injEq]
      exact ⟨e3, hx.trans hx'.symm, hp.trans hp'.symm, hsl.trans hsl'.symm⟩

theorem sliceStep_frames {ir : PackedIrProg} (blk : MachBlock) (hc : SlicesChained ir blk)
    (si : Nat) (hsi : si < max 1 blk.slices.size) (x : State × List Frame × UInt8)
    (h : FrameAgree ir x.1.hints ∧ FramesInv ir x.2.1 (sliceOf blk si).startPc.toNat ∧
      FramesOk x.1.hints x.2.1 (sliceOf blk si).startPc.toNat ∧
      ∀ k, (sliceOf blk si).startPc.toNat ≤ k → (hint x.1.hints k).frame = 0) :
    FrameAgree ir (sliceStep ir blk x si).1.hints ∧
    FramesInv ir (sliceStep ir blk x si).2.1 (sliceOf blk si).endPc.toNat ∧
    FramesOk (sliceStep ir blk x si).1.hints (sliceStep ir blk x si).2.1
      (sliceOf blk si).endPc.toNat ∧
    ∀ k, (sliceOf blk si).endPc.toNat ≤ k → (hint (sliceStep ir blk x si).1.hints k).frame = 0 := by
  unfold sliceStep
  dsimp only
  generalize hr : scanFuel _ _ _ _ = r
  have hinv : FScan ir r := by
    rw [← hr]
    refine scanFuel_inv _ _ (FScan ir) (fun y hy _ => scanStep_fscan ir blk si y hy) _ _ ?_
    obtain ⟨hA, hF, hO, hfr⟩ := h
    have hq : ∀ k, (hint (sliceHead ir blk (sliceOf blk si) x.1).hints k).frame =
        (hint x.1.hints k).frame := fun k => sliceHead_frame ir blk _ x.1 k
    exact ⟨hA.congr hq, fun f hf => hF f (mem_kept hf),
      ⟨fun f hf => ⟨(hO.1 f (mem_kept hf)).1, by rw [hq]; exact (hO.1 f (mem_kept hf)).2⟩, fun f hf f' hf' => hO.2 f (mem_kept hf) f' (mem_kept hf')⟩,
      fun k hk => by rw [hq]; exact hfr k hk⟩
  have hpc : r.2.2.2.2 = (sliceOf blk si).endPc.toNat := by
    rw [← hr]
    exact scanFuel_pc ir blk si _ _ _ (hc.aligned si hsi) (Nat.le_refl _)
  rw [← hpc]
  split <;> exact hinv

theorem block_frames {ir : PackedIrProg} (blk : MachBlock) (hok : BlockOk ir blk) {s : State}
    (hA : FrameAgree ir s.hints)
    (hfr : ∀ k, blk.startPc.toNat ≤ k → (hint s.hints k).frame = 0) :
    FrameAgree ir (block ir blk s).hints ∧
    ∀ k, blk.endPc.toNat ≤ k → (hint (block ir blk s).hints k).frame = 0 := by
  rw [block_eq]
  have hb0 : boundary blk 0 = blk.startPc.toNat := by
    unfold boundary
    rw [ite_pos' (by omega : 0 < max 1 blk.slices.size), hok.first]
  have hbN : boundary blk (max 1 blk.slices.size) = blk.endPc.toNat := by
    unfold boundary
    rw [ite_neg' (Nat.lt_irrefl _)]
  have key := foldl_range_inv (sliceStep ir blk)
    (fun i (x : State × List Frame × UInt8) =>
      FrameAgree ir x.1.hints ∧ FramesInv ir x.2.1 (boundary blk i) ∧
      FramesOk x.1.hints x.2.1 (boundary blk i) ∧
      ∀ k, boundary blk i ≤ k → (hint x.1.hints k).frame = 0)
    (max 1 blk.slices.size) 0 (s, [], 13) ?_ ?_
  · simp only [Nat.zero_add, hbN] at key
    exact ⟨key.1, key.2.2.2⟩
  · rw [hb0]
    exact ⟨hA, fun _ m => absurd m List.not_mem_nil, ⟨fun _ m => absurd m List.not_mem_nil,
      fun _ m => absurd m List.not_mem_nil⟩, hfr⟩
  · intro i x _ hi hx
    have hi' : i < max 1 blk.slices.size := by omega
    have hbi : boundary blk i = (sliceOf blk i).startPc.toNat := by
      unfold boundary
      rw [ite_pos' hi']
    rw [hbi] at hx
    rw [← hok.next i hi']
    exact sliceStep_frames blk hok.chained i hi' x hx

/-- **Frame-mirror hints of `plan` agree.** -/
theorem plan_frameAgree (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) :
    FrameAgree ir (plan ir n getBlock edges) := by
  rw [plan_eq]
  have key := foldl_range_inv (planStep ir n getBlock edges)
    (fun i (x : State × UInt32 × Option MachBlock) =>
      FrameAgree ir x.1.hints ∧
      (∀ k, frontier getBlock i ≤ k → (hint x.1.hints k).frame = 0) ∧
      (i < n → x.2.2 = some (getBlock i)))
    n 0 (planInit ir n getBlock) ?_ ?_
  · exact key.1
  · refine ⟨fun k hk => ?_, fun k _ => ?_, fun h0 => by unfold planInit; simp [h0]⟩
    · exact absurd (by
        show (hint (Array.replicate ir.numSlots {}) k).frame = 0
        rw [hint_replicate]) hk
    · show (hint (Array.replicate ir.numSlots {}) k).frame = 0
      rw [hint_replicate]
  · intro i x _ hi ⟨hA, hfr, hcur⟩
    have hi' : i < n := by omega
    have ok := hok.block i hi'
    have hle := hok.frontier_le hi'
    have hlt := ok.lt
    rw [frontier_succ]
    unfold planStep
    dsimp only
    rw [hcur hi']
    dsimp only [Option.getD]
    split
    · exact ⟨hA, fun k hk => hfr k (by omega), fun h => by simp [h]⟩
    · have hE : ∀ k, (hint (enterState x.1 x.2.1 (getBlock i)).hints k).frame =
          (hint x.1.hints k).frame :=
        fun k => by rw [(enterState_after x.1 x.2.1 (getBlock i)).1.1]
      obtain ⟨b1, b2⟩ := block_frames (getBlock i) ok (hA.congr hE)
        (fun k hk => by rw [hE]; exact hfr k (by omega))
      exact ⟨b1, b2, fun h => by simp [h]⟩

/-- **A forwarded load and its store name the same XMM register in the final plan.** This is
    `plan_frame_load` with the register agreement added. -/
theorem plan_frame_agree (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (hok : PlanOk ir n getBlock) (pc' : Nat) (dst : Reg)
    (off : Int16) (hload : ir.getSlot pc' = .fastFrameLoad .b8 dst off)
    (hhint : (hint (plan ir n getBlock edges) pc').frame ≠ 0) :
    dst < 10 ∧ ∃ pc0 src, ir.getSlot pc0 = .fastFrameStoreReg .b8 src off ∧ src < 10 ∧
      KeptPath ir off (pc0 + 1) pc' ∧
      (hint (plan ir n getBlock edges) pc0).frame = (hint (plan ir n getBlock edges) pc').frame := by
  rcases plan_frameAgree ir n getBlock edges hok pc' hhint with
    ⟨src, off', hs, _⟩ | ⟨dst', off', pc0, src, hl, hd, hs, hlt, hp, he⟩
  · rw [hload] at hs
    cases hs
  · rw [hload] at hl
    cases hl
    exact ⟨hd, pc0, src, hs, hlt, hp, he⟩

#trjitt_verify_axioms forward_agree
#trjitt_verify_axioms scanStep_fscan
#trjitt_verify_axioms plan_frameAgree
#trjitt_verify_axioms plan_frame_agree

end Trjitt.Backend.X64XmmLiveProofs
