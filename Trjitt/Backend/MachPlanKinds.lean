import Trjitt.Backend.MachPlanWindowCover
import Trjitt.Ir.TailsWf

/-!
# What the slices of a plan hold

`planned_kinds`: every slice `buildMachPlan` makes is a plain one with no window access and no comparison of keys in it, the slice of a comparison, or
one behind guards (`Made`): it starts with a window access, the simulation carries its checks across every operation behind that (`Inner`), only
its last operation writes the base register of a guard, and each guard is that of an access in it.
-/

namespace Trjitt.Backend.MachPlanWindowProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach

/-! ## 1. Slots -/

/-- Slot `pc` is no window access and no window check. -/
def NoAccess (ir : PackedIrProg) (pc : Nat) : Prop := (IrOpView.byte0 (rawLoAt ir pc) == 24) = false ∧ winInfo ir pc = none

/-- Window accesses, paired or not, and window checks. -/
def _root_.Trjitt.Ir.IrOpView.isAccess : IrOpView → Bool
  | .checkedWindow .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => true
  | _ => false

theorem noAccess_of {ir : PackedIrProg} {pc : Nat} (h : (ir.getSlot pc).isAccess = false) : NoAccess ir pc := by
  unfold NoAccess winInfo fastWinInfoRawCPS
  change (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _).isAccess = _ at h
  rw [← rawLoAt_eq] at h
  generalize rawLoAt ir pc = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h
    have h'' : 29 ≤ (IrOpView.byte0 lo).toNat := UInt8.le_iff_toNat_le.mp h'
    have ne : ∀ k : UInt8, k.toNat < 29 → (IrOpView.byte0 lo == k) = false := fun k hk =>
      beq_eq_false_iff_ne.mpr fun e => by rw [e] at h''; omega
    refine ⟨ne 24 (by decide), ?_⟩
    dsimp only
    rw [ne 25 (by decide), ne 26 (by decide), ne 27 (by decide)]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, ge_iff_le, h']
    generalize MacroKind.ofU8 (IrOpView.byte1 lo) = k at h ⊢
    cases k <;> first | rfl | cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h ⊢
    first
      | (cases h; done)
      | exact ⟨by decide, rfl⟩

/-- Slot `pc` is no comparison of two keys, as the planner reads it. -/
def NoKey (ir : PackedIrProg) (pc : Nat) : Prop :=
  (decide (IrOpView.byte0 (rawLoAt ir pc) ≥ 29) && MacroKind.ofU8 (IrOpView.byte1 (rawLoAt ir pc)) == .pubkeyEqBranch) = false

theorem NoKey.slot {ir : PackedIrProg} {pc : Nat} (h : NoKey ir pc) {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} :
    ir.getSlot pc ≠ .macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1 := fun e => by
  obtain ⟨h1, h2, -⟩ := macro_raw e
  unfold NoKey at h
  rw [h2, decide_eq_true h1] at h; cases h

/-- A conditional branch, fused with a test or not. -/
def branches : IrOpView → Bool
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. => true
  | _ => false

/-- An operation a guarded slice may hold behind its first. -/
def Inner (ir : PackedIrProg) (pc : Nat) : Prop := carries (ir.getSlot pc) = true ∧ branches (ir.getSlot pc) = false

abbrev closes : UInt64 → Bool := planner_const% rawClosesBeforeSlice

/-- What the planner asks of an operation without a window access before it takes it into a guarded slice. -/
theorem inner_none {ir : PackedIrProg} {pc : Nat} (hc : closes (rawLoAt ir pc) = false) (h24 : (IrOpView.byte0 (rawLoAt ir pc) == 24) = false)
    (hm : (decide (IrOpView.byte0 (rawLoAt ir pc) ≥ 29) && !carries (ir.getSlot pc)) = false)
    (hs : (IrOpView.byte0 (rawLoAt ir pc) == 8 || IrOpView.byte0 (rawLoAt ir pc) == 9) = false) (hr : hasReg (defMask (rawLoAt ir pc)) 10 = false) :
    Inner ir pc := by
  have hc : (IrOpView.byte0 (rawLoAt ir pc) == 0 || (decide (10 ≤ IrOpView.byte0 (rawLoAt ir pc)) && decide (IrOpView.byte0 (rawLoAt ir pc) ≤ 18)) ||
    IrOpView.byte0 (rawLoAt ir pc) == 28) = false := hc
  rw [defMask_slot (or_split' (by rw [hc]; decide)).2] at hr
  unfold Inner
  change (_ && !carries (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _)) = _ at hm
  change hasReg (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _).defRegMask 10 = _ at hr
  show carries (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _) = true ∧ branches (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _) = false
  rw [← rawLoAt_eq] at hm hr ⊢
  generalize rawLoAt ir pc = lo at h24 hc hm hs hr ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decide_eq_true h', Bool.true_and] at hm
    exact ⟨by simpa using hm, by rw [decodeSlot_macro _ _ h']; rfl⟩
  all_goals
    unfold IrOpView.decodeSlot at hr ⊢
    simp only [h'] at h24 hc hs hr ⊢
    first
      | (exact absurd h24 (by decide))
      | (exact absurd hs (by decide))
      | (exact absurd hc (by decide))
      | (exact ⟨rfl, rfl⟩)
      | (exact absurd (show hasReg ((1 : UInt16) <<< 10) 10 = false from hr) (by decide))
      | skip
  refine ⟨bne_iff_ne.mpr fun e => ?_, rfl⟩
  rw [e] at hr; exact absurd (show hasReg (IrOpView.regBit 10) 10 = false from hr) (by decide)

/-- The same of one with a window access. -/
theorem inner_some {ir : PackedIrProg} {pc : Nat} {x : Access} (hm : (decide (IrOpView.byte0 (rawLoAt ir pc) ≥ 29) && !carries (ir.getSlot pc)) = false)
    (hw : winInfo ir pc = some x) : Inner ir pc := by
  unfold Inner
  unfold winInfo fastWinInfoRawCPS at hw
  change (_ && !carries (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _)) = _ at hm
  show carries (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _) = true ∧ branches (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _) = false
  rw [← rawLoAt_eq] at hm ⊢
  generalize rawLoAt ir pc = lo at hm hw ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decide_eq_true h', Bool.true_and] at hm
    exact ⟨by simpa using hm, by rw [decodeSlot_macro _ _ h']; rfl⟩
  all_goals
    unfold IrOpView.decodeSlot
    simp only [h'] at hw ⊢
    first
      | exact ⟨rfl, rfl⟩
      | exact nomatch hw

/-! ## 2. A guarded slice -/

/-- What a slice from `sl` to `e` behind the guards `gs` holds. -/
structure Made (ir : PackedIrProg) (sl e : Nat) (gs : List Access) : Prop where
  inner  : ∀ i, Strides ir sl i → sl < i → i < e → Inner ir i
  bases  : ∀ g ∈ gs, ∀ i, Strides ir sl i → i + (ir.getSlot i).slotStride < e → hasReg (defMask (rawLoAt ir i)) g.base = false
  source : ∀ g ∈ gs, ∃ i x, Strides ir sl i ∧ i < e ∧ winInfo ir i = some x ∧ x.ws = g.ws ∧ x.base = g.base ∧ x.span = g.span
  /-- A guard asks for write access only if something writes. -/
  writes : ∀ g ∈ gs, g.wr = true → ∃ i x, Strides ir sl i ∧ i < e ∧ winInfo ir i = some x ∧ x.wr = true
  differ : gs.Pairwise fun a b => a.ws ≠ b.ws

/-- The state of the slice builder at `j`, beside `Inv`. -/
structure Built (ir : PackedIrProg) (ep sl j : Nat) (gs : List Access) : Prop where
  inner  : ∀ i, Strides ir sl i → sl < i → i < j → Inner ir i
  source : ∀ g ∈ gs, ∃ i x, Strides ir sl i ∧ i < j ∧ i < ep ∧ winInfo ir i = some x ∧ x.ws = g.ws ∧ x.base = g.base ∧ x.span = g.span
  writes : ∀ g ∈ gs, g.wr = true → ∃ i x, Strides ir sl i ∧ i < j ∧ i < ep ∧ winInfo ir i = some x ∧ x.wr = true
  differ : gs.Pairwise fun a b => a.ws ≠ b.ws

/-- The guards of a slice, as the planner compares them. -/
def guardsOfKind : SliceKind → List Access
  | .plain => []
  | .guarded1 g => [ofPlan g]
  | .guarded2 g h => [ofPlan g, ofPlan h]

def OutMade (ir : PackedIrProg) (sls out : Array MachSlice) : Prop :=
  ∃ s, out = sls.push s ∧ s.kind ≠ .plain ∧ Made ir s.startPc.toNat s.endPc.toNat (guardsOfKind s.kind)

section Loop
variable {ir : PackedIrProg} {endPc slStartPc slCuBefore myDeopt : UInt32} {sls : Array MachSlice}

theorem finish_made {j : Nat} {slCu : UInt32} {g0 g1 : Access} {hasG1 clob0 clob1 : Bool} (h : Built ir endPc.toNat slStartPc.toNat j (guards g0 hasG1 g1))
    (hb : ∀ g ∈ guards g0 hasG1 g1, ∀ i, Strides ir slStartPc.toNat i → i + (ir.getSlot i).slotStride < j → hasReg (defMask (rawLoAt ir i)) g.base = false) :
    OutMade ir sls (finishGuardedSlicePush endPc.toNat endPc j slStartPc slCuBefore slCu myDeopt sls
      g0.ws g0.wr g0.base g0.min g0.span hasG1 g1.ws g1.wr g1.base g1.min g1.span clob0 clob1) := by
  have he : (sliceEnd endPc.toNat endPc j).toNat ≤ j ∧ ∀ i, i < j → i < endPc.toNat → i < (sliceEnd endPc.toNat endPc j).toNat := by
    unfold sliceEnd
    split
    · next hlt => rw [toNat_toUInt32_of_lt hlt]; exact ⟨Nat.le_refl _, fun _ h _ => h⟩
    · next hge => exact ⟨by omega, fun _ _ h => h⟩
  have hc : Made ir slStartPc.toNat (sliceEnd endPc.toNat endPc j).toNat (guards g0 hasG1 g1) :=
    ⟨fun i h1 h2 h3 => h.inner i h1 h2 (by omega), fun g hg i h1 h2 => hb g hg i h1 (by omega),
      fun g hg => by obtain ⟨i, x, h1, h2, h3, h4⟩ := h.source g hg; exact ⟨i, x, h1, he.2 i h2 h3, h4⟩,
      fun g hg hw => by obtain ⟨i, x, h1, h2, h3, h4⟩ := h.writes g hg hw; exact ⟨i, x, h1, he.2 i h2 h3, h4⟩, h.differ⟩
  unfold finishGuardedSlicePush
  cases hasG1
  · exact ⟨_, rfl, (fun h => nomatch h), hc⟩
  · exact ⟨_, rfl, (fun h => nomatch h), hc⟩

variable {sl j ep : Nat} {g0 g1 x : Access} {hasG1 e : Bool} {mask : UInt16} {gs gs' : List Access}

/-- Before the operation at `j`. -/
theorem free_here (h : Inv ir sl j gs mask) : ∀ g ∈ gs, ∀ i, Strides ir sl i → i + (ir.getSlot i).slotStride < j → hasReg (defMask (rawLoAt ir i)) g.base = false :=
  fun g hg i h1 h2 => h.free g hg i h1 (by omega)

/-- Behind it. -/
theorem free_next (h : Inv ir sl j gs mask) (hb : ∀ g' ∈ gs', (∃ g ∈ gs, g.base = g'.base) ∨ hasReg mask g'.base = false) :
    ∀ g ∈ gs', ∀ i, Strides ir sl i → i + (ir.getSlot i).slotStride < j + rawStrideOf (rawLoAt ir j) → hasReg (defMask (rawLoAt ir i)) g.base = false := by
  intro g' hm i h1 h2
  have hp := (ir.getSlot i).slotStride_pos
  rcases boundary h.path h1 (by omega) with h3 | rfl
  · rcases hb g' hm with ⟨g, hmg, he⟩ | hn
    · rw [← he]; exact h.free g hmg i h1 h3
    · cases hc : hasReg (defMask (rawLoAt ir i)) g'.base with
      | false => rfl
      | true => rw [h.mask _ i h1 h3 hc] at hn; cases hn
  · rw [rawStrideOf_eq] at h2; omega

theorem Built.step (h : Built ir ep sl j gs) (hp : Strides ir sl j) (hj : j < ep) (hi : sl < j → Inner ir j) (hd : gs'.Pairwise fun a b => a.ws ≠ b.ws)
    (hs : ∀ g' ∈ gs', (∃ g ∈ gs, g.ws = g'.ws ∧ g.base = g'.base ∧ g.span = g'.span) ∨
      ∃ x, winInfo ir j = some x ∧ x.ws = g'.ws ∧ x.base = g'.base ∧ x.span = g'.span)
    (hw : ∀ g' ∈ gs', g'.wr = true → (∃ g ∈ gs, g.wr = true) ∨ ∃ x, winInfo ir j = some x ∧ x.wr = true) : Built ir ep sl (j + rawStrideOf (rawLoAt ir j)) gs' := by
  have hpos : 0 < rawStrideOf (rawLoAt ir j) := by rw [rawStrideOf_eq]; exact (ir.getSlot j).slotStride_pos
  refine ⟨fun i h1 h2 h3 => ?_, fun g' hg' => ?_, fun g' hg' hx => ?_, hd⟩
  · rcases boundary hp h1 h3 with h3 | rfl
    · exact h.inner i h1 h2 h3
    · exact hi h2
  · rcases hs g' hg' with ⟨g, hg, e1, e2, e3⟩ | ⟨x, hx, e⟩
    · obtain ⟨i, x, h1, h2, h3, h4, h5, h6, h7⟩ := h.source g hg
      exact ⟨i, x, h1, by omega, h3, h4, h5.trans e1, h6.trans e2, h7.trans e3⟩
    · exact ⟨j, x, hp, by omega, hj, hx, e⟩
  · rcases hw g' hg' hx with ⟨g, hg, e⟩ | ⟨x, hx, e⟩
    · obtain ⟨i, x, h1, h2, h3, h4⟩ := h.writes g hg e
      exact ⟨i, x, h1, by omega, h3, h4⟩
    · exact ⟨j, x, hp, by omega, hj, hx, e⟩

/-- A grown guard has the bytes of the old one or of the access. -/
theorem grown_span (g x : Access) (e : Bool) : (grown g x e).span = g.span ∨ (grown g x e).span = x.span := by
  show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
  split
  · exact .inr rfl
  · exact .inl rfl

theorem grown_writes {g x : Access} {e : Bool} (h : (grown g x e).wr = true) : g.wr = true ∨ x.wr = true := by
  change (if _ then _ else _) = true at h
  split at h
  · exact Bool.or_eq_true_iff.mp h
  · exact .inl h

theorem built0 (h : Built ir ep sl j (guards g0 hasG1 g1)) (hp : Strides ir sl j) (hj : j < ep) (hi : sl < j → Inner ir j) (hw : winInfo ir j = some x)
    (h1 : x.ws = g0.ws) (h2 : x.base = g0.base) : Built ir ep sl (j + rawStrideOf (rawLoAt ir j)) (guards (grown g0 x e) hasG1 g1) := by
  refine h.step hp hj hi ?_ (fun g' hg' => ?_) fun g' hg' hx => ?_
  · have := h.differ
    cases hasG1 with
    | false => exact List.pairwise_singleton _ _
    | true => exact List.pairwise_cons.mpr ⟨fun a ha => (List.pairwise_cons.mp this).1 a ha, List.pairwise_singleton _ _⟩
  · rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
    · exact (grown_span g0 x e).imp (fun e => ⟨g0, g0_mem .., rfl, rfl, e.symm⟩) fun e => ⟨x, hw, h1, h2, e.symm⟩
    · subst hb; exact .inl ⟨_, g1_mem .., rfl, rfl, rfl⟩
  · rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
    · exact (grown_writes hx).imp (fun e => ⟨g0, g0_mem .., e⟩) fun e => ⟨x, hw, e⟩
    · subst hb; exact .inl ⟨_, g1_mem .., hx⟩

theorem built1 (h : Built ir ep sl j (guards g0 true g1)) (hp : Strides ir sl j) (hj : j < ep) (hi : sl < j → Inner ir j) (hw : winInfo ir j = some x)
    (h1 : x.ws = g1.ws) (h2 : x.base = g1.base) : Built ir ep sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true (grown g1 x e)) := by
  refine h.step hp hj hi (List.pairwise_cons.mpr ⟨fun a ha => by rw [List.mem_singleton.mp ha]; exact (List.pairwise_cons.mp h.differ).1 g1 List.mem_cons_self, List.pairwise_singleton _ _⟩) (fun g' hg' => ?_) fun g' hg' hx => ?_
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem .., rfl, rfl, rfl⟩
    · exact (grown_span g1 x e).imp (fun e => ⟨g1, g1_mem .., rfl, rfl, e.symm⟩) fun e => ⟨x, hw, h1, h2, e.symm⟩
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem .., hx⟩
    · exact (grown_writes hx).imp (fun e => ⟨g1, g1_mem .., e⟩) fun e => ⟨x, hw, e⟩

theorem builtN (h : Built ir ep sl j (guards g0 false g1)) (hp : Strides ir sl j) (hj : j < ep) (hi : sl < j → Inner ir j) (hw : winInfo ir j = some x)
    (h1 : x.ws ≠ g0.ws) : Built ir ep sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true x) := by
  refine h.step hp hj hi (List.pairwise_cons.mpr ⟨fun a ha => by rw [List.mem_singleton.mp ha]; exact Ne.symm h1, List.pairwise_singleton _ _⟩) (fun g' hg' => ?_) fun g' hg' hx => ?_
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem _ g1 false, rfl, rfl, rfl⟩
    · exact .inr ⟨_, hw, rfl, rfl, rfl⟩
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem _ g1 false, hx⟩
    · exact .inr ⟨_, hw, hx⟩

theorem fit_parts {a b c : Bool} (h : ((a && b) && c) = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all

theorem new_slot {a b c : Bool} (h : (!a && b && !c) = true) : b = true := by cases b <;> simp_all

set_option maxHeartbeats 800000 in
theorem loop_made (ir : PackedIrProg) (endPc slStartPc slCuBefore myDeopt : UInt32) (sls : Array MachSlice)
    (hno : ∀ i, Strides ir slStartPc.toNat i → i < endPc.toNat → (IrOpView.byte0 (rawLoAt ir i) == 24) = false) :
    ∀ (fuel j : Nat) (s0 : UInt8) (p0 : Bool) (b0 : Reg) (m0 : Int32) (n0 : UInt32) (g0E hasG1 : Bool)
      (s1 : UInt8) (p1 : Bool) (b1 : Reg) (m1 : Int32) (n1 : UInt32) (g1E : Bool) (mask : UInt16)
      (c0 c1 : Bool) (cu : UInt32),
      Inv ir slStartPc.toNat j (guards ⟨s0, p0, b0, m0, n0⟩ hasG1 ⟨s1, p1, b1, m1, n1⟩) mask →
      Built ir endPc.toNat slStartPc.toNat j (guards ⟨s0, p0, b0, m0, n0⟩ hasG1 ⟨s1, p1, b1, m1, n1⟩) →
      OutMade ir sls (buildGuardedSliceLoop ir endPc.toNat endPc slStartPc slCuBefore myDeopt sls fuel j
        s0 p0 b0 m0 n0 g0E hasG1 s1 p1 b1 m1 n1 g1E mask c0 c1 cu)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, B => finish_made B (free_here h)
  | fuel + 1, j, s0, p0, b0, m0, n0, g0E, hasG1, s1, p1, b1, m1, n1, g1E, mask, c0, c1, cu, h, B => by
    unfold buildGuardedSliceLoop
    dsimp +zetaHave
    split
    rotate_left
    · exact finish_made B (free_here h)
    rename_i hj
    split
    · exact finish_made B (free_here h)
    rename_i hclose
    have h24 := hno j h.path hj
    split
    · rename_i htag
      rw [h24] at htag; cases htag
    split
    · exact finish_made B (free_here h)
    rename_i hmac
    rw [cps_eq]
    cases hw : winInfo ir j with
    | none =>
      dsimp only
      split
      · exact finish_made B (free_here h)
      · rename_i hc
        obtain ⟨h1, h2⟩ := or_split hc
        obtain ⟨h0, h1⟩ := or_split' (by rw [h1]; decide)
        obtain ⟨h0, h10⟩ := or_split' (by rw [h0]; decide)
        exact loop_made ir endPc slStartPc slCuBefore myDeopt sls hno fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (skip_inv h hw h1 h2) (B.step h.path hj (fun _ => inner_none (Bool.not_eq_true _ ▸ hclose) h24 (Bool.not_eq_true _ ▸ hmac) h0 h10) B.differ
            (fun g hg => .inl ⟨g, hg, rfl, rfl, rfl⟩) fun g hg hx => .inl ⟨g, hg, hx⟩)
    | some x =>
      have hin : slStartPc.toNat < j → Inner ir j := fun _ => inner_some (Bool.not_eq_true _ ▸ hmac) hw
      dsimp only
      split
      · rename_i hws
        split
        · rename_i hc
          have hn := grown_new (g := ⟨s0, p0, b0, m0, n0⟩) hws hc
          have hb := beq_iff_eq.mp (fit_parts hc).1
          have B' := built0 (e := g0E) B h.path hj hin hw (beq_iff_eq.mp hws) hb
          split
          · exact finish_made (g0 := grown _ x g0E) B' (free_next h fun g' hg' => by
              rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
              · exact .inl ⟨_, g0_mem .., rfl⟩
              · subst hb; exact .inl ⟨_, g1_mem .., rfl⟩)
          · rename_i hd
            obtain ⟨h1, h2⟩ := or_split hd
            exact loop_made ir endPc slStartPc slCuBefore myDeopt sls hno fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ (take0_inv h hw hn h1 h2) B'
        · exact finish_made B (free_here h)
      split
      · rename_i hws
        rw [Bool.and_eq_true] at hws
        obtain ⟨hb, hws⟩ := hws
        subst hb
        split
        · rename_i hc
          have hn := grown_new (g := ⟨s1, p1, b1, m1, n1⟩) hws hc
          have hb := beq_iff_eq.mp (fit_parts hc).1
          have B' := built1 (e := g1E) B h.path hj hin hw (beq_iff_eq.mp hws) hb
          split
          · exact finish_made (g1 := grown _ x g1E) B' (free_next h fun g' hg' => by
              rcases mem_guards hg' with rfl | ⟨-, rfl⟩
              · exact .inl ⟨_, g0_mem .., rfl⟩
              · exact .inl ⟨_, g1_mem .., rfl⟩)
          · rename_i hd
            obtain ⟨h1, h2⟩ := or_split' hd
            exact loop_made ir endPc slStartPc slCuBefore myDeopt sls hno fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ (take1_inv h hw hn h1 h2) B'
        · exact finish_made B (free_here h)
      split
      · rename_i hc
        have hne := bne_iff_ne.mp (new_slot hc)
        obtain ⟨h1, h3⟩ := and_split hc
        subst h1
        have B' := builtN B h.path hj hin hw hne
        split
        · exact finish_made (hasG1 := true) (g1 := x) B' (free_next h fun g' hg' => by
            rcases mem_guards hg' with rfl | ⟨-, rfl⟩
            · exact .inl ⟨_, g0_mem _ _ false, rfl⟩
            · exact .inr h3)
        · rename_i hd
          obtain ⟨h1, h2⟩ := or_split' hd
          exact loop_made ir endPc slStartPc slCuBefore myDeopt sls hno fuel _ _ _ _ _ _ _ true _ _ _ _ _ _ _ _ _
            _ (takeN_inv h (fun y hy => by rw [hw] at hy; exact (Option.some.inj hy).symm) h3 h1 h2) B'
      · exact finish_made B (free_here h)

end Loop

/-! ## 3. Every slice -/

/-- What a slice holds, by its kind. -/
inductive Kind (ir : PackedIrProg) (s : MachSlice) : Prop
  | plain (hk : s.kind = .plain) (head : ∀ id, pubkeySliceRaw? ir s.startPc.toNat id (rawLoAt ir s.startPc.toNat) = none)
      (ops : ∀ q, Strides ir s.startPc.toNat q → q < s.endPc.toNat → winInfo ir q = none ∧ (s.startPc.toNat < q → NoKey ir q))
  | key (id : UInt32) (hk : pubkeySliceRaw? ir s.startPc.toNat id (rawLoAt ir s.startPc.toNat) = some s.kind)
  | guarded (hk : s.kind ≠ .plain) (head : (winInfo ir s.startPc.toNat).isSome = true) (made : Made ir s.startPc.toNat s.endPc.toNat (guardsOfKind s.kind))

theorem mem_push {α : Type} {P : α → Prop} {a : Array α} {x : α} (h : ∀ y ∈ a.toList, P y) (hx : P x) : ∀ y ∈ (a.push x).toList, P y := fun y hy => by
  rw [Array.toList_push] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]; exact hx

/-- A plain slice ends in front of a window access or a comparison. -/
theorem plainLoop_ops (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) : ∀ (fuel jCur : Nat) (slCu : UInt32), ∃ j n,
    buildPlainSliceLoop ir ep endPc fuel jCur slCu = ((sliceEnd ep endPc j).toUInt64 <<< 32) ||| (slCu + n.toUInt32).toUInt64 ∧
    CuRun ir ep jCur j n ∧ ∀ pc, Strides ir jCur pc → pc < j → winInfo ir pc = none ∧ NoKey ir pc
  | 0, jCur, slCu => ⟨jCur, 0, by rw [u32_add_zero]; rfl, .refl _, fun pc h hlt => by have := h.le; omega⟩
  | fuel + 1, jCur, slCu => by
    have here : ∀ pc, Strides ir jCur pc → pc < jCur → winInfo ir pc = none ∧ NoKey ir pc := fun pc h hlt => by have := h.le; omega
    unfold buildPlainSliceLoop
    split
    · rename_i hj
      dsimp only
      split
      · refine ⟨jCur, 0, ?_, .refl _, here⟩
        simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]
      · rename_i hstop
        obtain ⟨j, n, heq, hrun, hk⟩ := plainLoop_ops ir ep endPc fuel (jCur + rawStrideOf (rawLoAt ir jCur))
          (slCu + (rawMaxCuOf (rawLoAt ir jCur)).toUInt32)
        refine ⟨j, (ir.getSlot jCur).maxCu + n, ?_, .step hj ?_, fun pc h hlt => ?_⟩
        · rw [heq, toUInt32_add, ← u32_add_assoc, rawMaxCuOf_eq]
        · rw [← rawStrideOf_eq]; exact hrun
        · cases h with
          | refl =>
            simp only [Bool.or_eq_true, not_or] at hstop
            refine ⟨?_, Bool.eq_false_iff.mpr hstop.1.2⟩
            have h2 := hstop.2
            rw [cps_eq] at h2
            cases hw : winInfo ir jCur with
            | none => rfl
            | some x => rw [hw] at h2; exact absurd rfl h2
          | step h => rw [← rawStrideOf_eq] at h; exact hk pc h hlt
    · rename_i hj
      refine ⟨jCur, 0, ?_, .refl _, here⟩
      simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]

/-- Where a guarded slice ends, the next one starts. -/
theorem guarded_next {ir : PackedIrProg} {endPc cuB cuS : UInt32} {sls out : Array MachSlice} {sp cur : Nat} (hc : Strides ir sp cur)
    (h : GuardedOut ir endPc.toNat endPc cur.toUInt32 cuB sls (cur + rawStrideOf (rawLoAt ir cur)) cuS out)
    (hlt : (out[out.size - 1]!).endPc.toNat < endPc.toNat) : Strides ir sp (out[out.size - 1]!).endPc.toNat := by
  obtain ⟨j, n, k, rfl, hrun⟩ := h
  rw [push_last] at hlt ⊢
  by_cases hj : j < endPc.toNat
  · rw [show (_ : MachSlice).endPc.toNat = j from sliceEnd_toNat_lt hj]
    have := hrun.strides
    rw [rawStrideOf_eq] at this
    exact hc.trans (.step this)
  · rw [show (_ : MachSlice).endPc = endPc from sliceEnd_ge (by omega)] at hlt; exact absurd hlt (Nat.lt_irrefl _)

theorem outer_kinds (ir : PackedIrProg) (endPc : UInt32) {sp : Nat}
    (hn : ∀ pc, Strides ir sp pc → pc < endPc.toNat → (IrOpView.byte0 (rawLoAt ir pc) == 24) = false) :
    ∀ (rem cur : Nat) (cu : UInt32) (sls : Array MachSlice) (d : UInt32), (cur < endPc.toNat → Strides ir sp cur) →
      (∀ s ∈ sls.toList, Kind ir s) → ∀ s ∈ (buildSlicesOuterLoop ir endPc.toNat endPc rem cur cu sls d).1.toList, Kind ir s
  | 0, _, _, _, _, _, h => h
  | rem + 1, cur, cu, sls, d, hc, h => by
    unfold buildSlicesOuterLoop
    split
    rotate_left
    · exact h
    rename_i hcur
    have hc := hc hcur
    have n1 := hn cur hc hcur
    have ecur : cur.toUInt32.toNat = cur := toNat_toUInt32_of_lt hcur
    dsimp only
    split
    · rename_i kind hpk
      refine outer_kinds ir endPc hn rem _ _ _ _ (fun _ => ?_) (mem_push h (.key d ?_))
      · rw [rawStrideOf_eq]; exact hc.snoc
      · rw [show (_ : MachSlice).startPc.toNat = cur from ecur]; exact hpk
    · rename_i hpk0
      rw [n1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cps_eq]
      cases hw : winInfo ir cur with
      | none =>
        dsimp only
        obtain ⟨j, n, hpk, hrun, hkey⟩ := plainLoop_ops ir endPc.toNat endPc (endPc.toNat - (cur + rawStrideOf (rawLoAt ir cur)))
          (cur + rawStrideOf (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
        rw [hpk, unpack_hi, unpack_lo]
        refine outer_kinds ir endPc hn rem _ _ _ _ (fun hlt => ?_) (mem_push h (.plain rfl ?_ ?_))
        · by_cases hj : j < endPc.toNat
          · rw [sliceEnd_toNat_lt hj]
            have := hrun.strides
            rw [rawStrideOf_eq] at this
            exact hc.trans (.step this)
          · rw [sliceEnd_ge (by omega)] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · intro id'
          rw [show (_ : MachSlice).startPc.toNat = cur from ecur]
          exact pubkeyRaw_none hpk0 id'
        · intro pc h1 h3
          dsimp only at h1 h3 ⊢
          rw [ecur] at h1 ⊢
          cases h1 with
          | refl => exact ⟨hw, fun h => absurd h (Nat.lt_irrefl _)⟩
          | step h1 =>
            have := hkey pc (by rw [rawStrideOf_eq]; exact h1) (by
              by_cases hj : j < endPc.toNat
              · rwa [sliceEnd_toNat_lt hj] at h3
              · rw [sliceEnd_ge (by omega)] at h3; omega)
            exact ⟨this.1, fun _ => this.2⟩
      | some x =>
        dsimp only
        have only : ∀ y, winInfo ir cur = some y → y = x := fun y hy => by rw [hw] at hy; exact (Option.some.inj hy).symm
        have hno : ∀ i, Strides ir cur.toUInt32.toNat i → i < endPc.toNat → (IrOpView.byte0 (rawLoAt ir i) == 24) = false :=
          fun i h1 h2 => hn i (hc.trans (by rw [ecur] at h1; exact h1)) h2
        have hpos : 0 < rawStrideOf (rawLoAt ir cur) := by rw [rawStrideOf_eq]; exact (ir.getSlot cur).slotStride_pos
        have B : Built ir endPc.toNat cur.toUInt32.toNat (cur + rawStrideOf (rawLoAt ir cur)) (guards x false ⟨0, false, 0, 0, 0⟩) := by
          rw [ecur]
          refine ⟨fun i h1 h2 h3 => ?_, fun g hg => ?_, fun g hg hx => ?_, List.pairwise_singleton _ _⟩
          · rcases boundary (.refl cur) h1 h3 with h | h <;> omega
          · rw [(mem_guards hg).resolve_right (by simp)]
            exact ⟨cur, x, .refl _, by omega, hcur, hw, rfl, rfl, rfl⟩
          · rw [(mem_guards hg).resolve_right (by simp)] at hx
            exact ⟨cur, x, .refl _, by omega, hcur, hw, hx⟩
        generalize ho : (if (planner_const% machMaskHasReg) ((planner_const% rawDefMaskOf) (rawLoAt ir cur)) x.base = true then _ else _ : Array MachSlice) = out
        have h1 : GuardedOut ir endPc.toNat endPc cur.toUInt32 cu sls (cur + rawStrideOf (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32 out := by
          rw [← ho]
          split
          · exact guardedOut_finish ..
          · exact buildGuardedSliceLoop_spec ..
        have h2 : OutMade ir sls out := by
          rw [← ho]
          split
          · refine finish_made (g0 := x) (g1 := ⟨0, false, 0, 0, 0⟩) (hasG1 := false) B fun g hg i h1 h2 => ?_
            rw [ecur] at h1
            have := (ir.getSlot i).slotStride_pos
            rcases boundary (.refl cur) h1 (by omega) with h | rfl
            · have := h1.le; omega
            · rw [rawStrideOf_eq] at h2; omega
          · rename_i hd
            exact loop_made ir endPc _ _ _ _ hno _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (start_inv hcur x only (Bool.not_eq_true _ ▸ hd) _) B
        refine outer_kinds ir endPc hn rem _ _ _ _ (guarded_next hc h1) ?_
        obtain ⟨s, rfl, h3, h4⟩ := h2
        obtain ⟨_, _, _, e, -⟩ := h1
        refine mem_push h (.guarded h3 ?_ h4)
        rw [(Array.push_eq_push.mp e).1]
        show (winInfo ir cur.toUInt32.toNat).isSome = true
        rw [ecur, hw]; rfl

theorem Kind.congr {ir ir' : PackedIrProg} (h : ∀ pc, ir'.getSlot pc = ir.getSlot pc) (h0 : ∀ pc, rawLoAt ir' pc = rawLoAt ir pc)
    (hw : ∀ pc, winInfo ir' pc = winInfo ir pc) (hp : ∀ pc id lo, pubkeySliceRaw? ir' pc id lo = pubkeySliceRaw? ir pc id lo) {s : MachSlice} (k : Kind ir' s) : Kind ir s := by
  have back : ∀ {a b}, Strides ir a b → Strides ir' a b := fun hs => MachPlanSliceProofs.Strides.congr (ir := ir') (ir' := ir) (fun pc => (h pc).symm) hs
  cases k with
  | plain hk head ops =>
    refine .plain hk (fun id => by rw [← h0, ← hp]; exact head id) fun q h1 h2 => ?_
    obtain ⟨o1, o2⟩ := ops q (back h1) h2
    refine ⟨by rw [← hw]; exact o1, fun hlt => ?_⟩
    have := o2 hlt
    unfold NoKey at this ⊢
    rwa [h0] at this
  | key id hk => exact .key id (by rw [← h0, ← hp]; exact hk)
  | guarded hk head made =>
    refine .guarded hk (by rw [← hw]; exact head) ⟨fun i h1 h2 h3 => ?_, fun g hg i h1 h2 => ?_, fun g hg => ?_, fun g hg hx => ?_, made.differ⟩
    · have := made.inner i (back h1) h2 h3
      unfold Inner at this ⊢; rwa [h] at this
    · rw [← h0]; exact made.bases g hg i (back h1) (by rw [h]; exact h2)
    · obtain ⟨i, x, h1, h2, h3, h4⟩ := made.source g hg
      exact ⟨i, x, MachPlanSliceProofs.Strides.congr (ir := ir) (ir' := ir') h h1, h2, by rw [← hw]; exact h3, h4⟩
    · obtain ⟨i, x, h1, h2, h3, h4⟩ := made.writes g hg hx
      exact ⟨i, x, MachPlanSliceProofs.Strides.congr (ir := ir) (ir' := ir') h h1, h2, by rw [← hw]; exact h3, h4⟩

theorem byte0_window {ir : PackedIrProg} {pc : Nat} (h : (ir.getSlot pc).fits = true) : (IrOpView.byte0 (rawLoAt ir pc) == 24) = false := by
  refine Bool.eq_false_iff.mpr fun h' => ?_
  have h' := beq_iff_eq.mp h'
  change (IrOpView.decodeSlot (ir.getSlotRaw pc).1 _).fits = _ at h
  rw [← rawLoAt_eq] at h
  unfold IrOpView.decodeSlot at h
  simp only [h'] at h
  cases h

/-- **What every slice of a plan holds**, in a program that caches no window. -/
theorem planned_kinds (ir : PackedIrProg) (cfg : CfgSummary)
    (hn : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ pc, Strides ir b.startPc.toNat pc → pc < b.endPc.toNat → (ir.getSlot pc).fits = true) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ s ∈ b.slices.toList, Kind ir s := by
  intro b hb
  have key : (∀ pc, Strides (Reach.directView ir) b.startPc.toNat pc → pc < b.endPc.toNat → ((Reach.directView ir).getSlot pc).fits = true) →
      ∀ s ∈ b.slices.toList, Kind (Reach.directView ir) s := by
    rw [buildMachPlan_blocks] at hb
    refine buildMachBlocksLoop_forall _ _ _ (fun b => (∀ pc, Strides _ b.startPc.toNat pc → pc < b.endPc.toNat → ((Reach.directView ir).getSlot pc).fits = true) →
      ∀ s ∈ b.slices.toList, Kind _ s) ?_ _ _ _ _ _ _ (fun b hb => by simp at hb) b hb
    intro i bid s e oocs faults d _ hn
    exact outer_kinds _ e (fun pc h1 h2 => byte0_window (hn pc h1 h2)) _ _ _ _ _ (fun _ => .refl _) (fun s hs => by simp at hs)
  intro s hs
  exact (key (fun pc h1 h2 => hn b hb pc (MachPlanSliceProofs.Strides.congr (ir := ir) (ir' := Reach.directView ir) (fun _ => rfl) h1) h2) s hs).congr (ir := ir) (ir' := Reach.directView ir)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

#trjitt_verify_axioms noAccess_of
#trjitt_verify_axioms inner_none
#trjitt_verify_axioms loop_made
#trjitt_verify_axioms planned_kinds

end Trjitt.Backend.MachPlanWindowProofs
