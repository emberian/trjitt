import Trjitt.Backend.MachPlanSliceProofs

/-!
# Window accesses of a guarded slice lie inside its guards

`buildMachPlan` widens the guards of a slice while it adds operations to it. `Covered`: every window
access of the slice, single or paired, names the slot of one of the slice's guards, starts at that
guard's base register and minimal offset, ends inside its span and is allowed by its permission, and no
operation of the slice before it writes that base register. `loop_cov`: the slice
builder returns a covered slice. `MachPlanWindowCover` carries this to every slice of a plan.

`winInfo_load`, `winInfo_storeReg`, `winInfo_storeImm`: what this says of the three access operations, in
the form the machine-level slot theorems take.
-/

namespace Trjitt.Backend.MachPlanWindowProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.MachPlanSliceProofs

/-! ## 1. What the planner reads of a slot -/

open Lean Elab Term in
/-- The planner's own test and mask, which `MachPlan` keeps private. -/
elab "planner_const% " n:ident : term =>
  return mkConst (mkPrivateNameCore `Trjitt.Backend.MachPlan (`Trjitt.Backend ++ n.getId))

open Lean Elab Tactic in
/-- Unfold a constant `MachPlan` keeps private. -/
elab "delta_planner " n:ident : tactic =>
  liftMetaTactic fun g => do
    let c := mkPrivateNameCore `Trjitt.Backend.MachPlan (`Trjitt.Backend ++ n.getId)
    return [← g.deltaTarget (· == c)]

/-- Whether register `r` is in `mask`. -/
abbrev hasReg : UInt16 → Reg → Bool := planner_const% machMaskHasReg

/-- The registers the slot with low word `lo` writes. -/
abbrev defMask : UInt64 → UInt16 := planner_const% rawDefMaskOf

/-- A window access: slot, permission needed, base register, start offset, bytes from there. -/
structure Access where
  ws   : UInt8
  wr   : Bool
  base : Reg
  min  : Int32
  span : UInt32

/-- The window access of slot `pc`, if it is one. -/
def winInfo (ir : PackedIrProg) (pc : Nat) (extend : Bool := true) : Option Access :=
  fastWinInfoRawCPS ir pc (rawLoAt ir pc) (fun a b c d e => some ⟨a, b, c, d, e⟩) (fun _ => none) extend

theorem cps_eq {α : Type} (ir : PackedIrProg) (pc : Nat)
    (h : UInt8 → Bool → Reg → Int32 → UInt32 → α) (m : Unit → α) :
    fastWinInfoRawCPS ir pc (rawLoAt ir pc) h m =
      match winInfo ir pc with
      | some x => h x.ws x.wr x.base x.min x.span
      | none => m () := by
  unfold winInfo fastWinInfoRawCPS
  dsimp +zetaHave
  repeat' first | rfl | split

/-- `x` lies inside the guard `g`. -/
structure In (x g : Access) : Prop where
  ws   : x.ws = g.ws
  base : x.base = g.base
  min  : x.min = g.min
  span : x.span ≤ g.span
  wr   : x.wr = true → g.wr = true

theorem In.refl (x : Access) : In x x := ⟨rfl, rfl, rfl, UInt32.le_refl _, id⟩

theorem In.trans {x y z : Access} (h1 : In x y) (h2 : In y z) : In x z :=
  ⟨h1.ws.trans h2.ws, h1.base.trans h2.base, h1.min.trans h2.min, UInt32.le_trans h1.span h2.span,
    fun h => h2.wr (h1.wr h)⟩

/-- The guard as the plan records it. -/
def ofPlan (g : WindowGuardPlan) : Access := ⟨g.winSlot, g.writable, g.baseReg, g.minOff, g.span⟩

/-! ## 2. The invariant -/

/-- Every access from `sl` up to `e` lies in one of `gs`, whose base register nothing before the
    access writes. -/
def Cover (ir : PackedIrProg) (sl e : Nat) (gs : List Access) : Prop :=
  ∀ j x, Strides ir sl j → j < e → winInfo ir j = some x → ∃ g ∈ gs, In x g ∧
    ∀ i, Strides ir sl i → i < j → hasReg (defMask (rawLoAt ir i)) g.base = false

/-- The state of the slice builder at `j`: the accesses so far are covered, no operation so far writes a
    base register, and `mask` has every register written. -/
structure Inv (ir : PackedIrProg) (sl j : Nat) (gs : List Access) (mask : UInt16) : Prop where
  path : Strides ir sl j
  cov  : Cover ir sl j gs
  free : ∀ g ∈ gs, ∀ i, Strides ir sl i → i < j → hasReg (defMask (rawLoAt ir i)) g.base = false
  mask : ∀ r i, Strides ir sl i → i < j → hasReg (defMask (rawLoAt ir i)) r = true → hasReg mask r = true

theorem hasReg_or (a b : UInt16) (r : Reg) : hasReg (a ||| b) r = (hasReg a r || hasReg b r) := by
  show (decide (r.toNat < 11) && ((a ||| b) &&& ((1 : UInt16) <<< r.toUInt16)) != 0) =
    ((decide (r.toNat < 11) && (a &&& ((1 : UInt16) <<< r.toUInt16)) != 0) ||
      (decide (r.toNat < 11) && (b &&& ((1 : UInt16) <<< r.toUInt16)) != 0))
  generalize (1 : UInt16) <<< r.toUInt16 = c
  have h : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
    apply UInt16.toBitVec_inj.mp
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or]
    exact BitVec.and_or_distrib_right
  have h0 : ∀ x y : UInt16, (x ||| y != 0) = (x != 0 || y != 0) := by
    intro x y
    have h1 : (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := by
      rw [← UInt16.toBitVec_inj, ← UInt16.toBitVec_inj (b := 0), ← UInt16.toBitVec_inj (b := 0),
        UInt16.toBitVec_or]
      exact BitVec.or_eq_zero_iff
    rw [Bool.eq_iff_iff, Bool.or_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne, ne_eq, h1]
    exact Decidable.not_and_iff_or_not
  rw [h, h0]
  cases decide (r.toNat < 11) <;> simp

theorem hasReg_zero (r : Reg) : hasReg 0 r = false := by
  show (decide (r.toNat < 11) && ((0 : UInt16) &&& ((1 : UInt16) <<< r.toUInt16)) != 0) = false
  have : (0 : UInt16) &&& ((1 : UInt16) <<< r.toUInt16) = 0 := by
    apply UInt16.toBitVec_inj.mp; simp
  rw [this]; simp

section Steps

variable {ir : PackedIrProg} {sl j : Nat} {gs gs' : List Access} {mask : UInt16}

/-- An operation boundary below the end of the operation at `j` is at or below `j`. -/
theorem boundary (hj : Strides ir sl j) {i : Nat} (hi : Strides ir sl i)
    (h : i < j + rawStrideOf (rawLoAt ir j)) : i < j ∨ i = j := by
  rcases Nat.lt_or_ge i j with h1 | h1
  · exact .inl h1
  · right
    cases hj.tail hi h1 with
    | refl => rfl
    | step h2 =>
      have := h2.le
      rw [rawStrideOf_eq] at h
      omega

theorem Cover.grow (h : Cover ir sl j gs) (hg : ∀ g ∈ gs, ∃ g' ∈ gs', In g g') : Cover ir sl j gs' := by
  intro i x hi hlt hx
  obtain ⟨g, hm, hin, hf⟩ := h i x hi hlt hx
  obtain ⟨g', hm', hin'⟩ := hg g hm
  exact ⟨g', hm', hin.trans hin', by rw [← hin'.base]; exact hf⟩

/-- Taking the operation at `j` into the slice. -/
theorem Inv.cover (h : Inv ir sl j gs mask) (hg : ∀ g ∈ gs, ∃ g' ∈ gs', In g g')
    (hx : ∀ x, winInfo ir j = some x → ∃ g' ∈ gs', In x g' ∧
      ∀ i, Strides ir sl i → i < j → hasReg (defMask (rawLoAt ir i)) g'.base = false) :
    Cover ir sl (j + rawStrideOf (rawLoAt ir j)) gs' := by
  intro i x hi hlt hxi
  rcases boundary h.path hi hlt with h1 | rfl
  · exact h.cov.grow hg i x hi h1 hxi
  · exact hx x hxi

theorem Inv.step (h : Inv ir sl j gs mask) (hg : ∀ g ∈ gs, ∃ g' ∈ gs', In g g')
    (hx : ∀ x, winInfo ir j = some x → ∃ g' ∈ gs', In x g')
    (hb : ∀ g' ∈ gs', (∃ g ∈ gs, g.base = g'.base) ∨ hasReg mask g'.base = false)
    (hd : ∀ g' ∈ gs', hasReg (defMask (rawLoAt ir j)) g'.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) gs' (mask ||| defMask (rawLoAt ir j)) := by
  have hfree : ∀ g' ∈ gs', ∀ i, Strides ir sl i → i < j →
      hasReg (defMask (rawLoAt ir i)) g'.base = false := by
    intro g' hm i hi hlt
    rcases hb g' hm with ⟨g, hmg, he⟩ | hn
    · rw [← he]; exact h.free g hmg i hi hlt
    · cases hc : hasReg (defMask (rawLoAt ir i)) g'.base with
      | false => rfl
      | true => rw [h.mask _ i hi hlt hc] at hn; cases hn
  refine ⟨?_, h.cover hg (fun x hx' => ?_), fun g' hm i hi hlt => ?_, fun r i hi hlt hr => ?_⟩
  · refine h.path.trans (.step ?_)
    rw [rawStrideOf_eq]; exact .refl _
  · obtain ⟨g', hm, hin⟩ := hx x hx'
    exact ⟨g', hm, hin, hfree g' hm⟩
  · rcases boundary h.path hi hlt with h1 | rfl
    · exact hfree g' hm i hi h1
    · exact hd g' hm
  · rw [hasReg_or, Bool.or_eq_true]
    rcases boundary h.path hi hlt with h1 | rfl
    · exact .inl (h.mask r i hi h1 hr)
    · exact .inr hr

end Steps

/-! ## 3. The slice builder -/

/-- The guards of a slice under construction. -/
def guards (g0 : Access) (hasG1 : Bool) (g1 : Access) : List Access := if hasG1 then [g0, g1] else [g0]

/-- The accesses of a finished slice lie in its guards. -/
def Covered (ir : PackedIrProg) (s : MachSlice) : Prop :=
  match s.kind with
  | .plain => True
  | .guarded1 g => Cover ir s.startPc.toNat s.endPc.toNat [ofPlan g]
  | .guarded2 g h => Cover ir s.startPc.toNat s.endPc.toNat [ofPlan g, ofPlan h]

/-- `out` is `sls` and one covered slice. -/
def OutCov (ir : PackedIrProg) (sls out : Array MachSlice) : Prop :=
  ∃ s, out = sls.push s ∧ Covered ir s

section Loop

variable {ir : PackedIrProg} {endPc slStartPc slCuBefore myDeopt : UInt32} {sls : Array MachSlice}

theorem finish_cov {j : Nat} {slCu : UInt32} {g0 g1 : Access} {hasG1 clob0 clob1 : Bool}
    (h : Cover ir slStartPc.toNat j (guards g0 hasG1 g1)) :
    OutCov ir sls (finishGuardedSlicePush endPc.toNat endPc j slStartPc slCuBefore slCu myDeopt sls
      g0.ws g0.wr g0.base g0.min g0.span hasG1 g1.ws g1.wr g1.base g1.min g1.span clob0 clob1) := by
  have he : (sliceEnd endPc.toNat endPc j).toNat ≤ j := by
    unfold sliceEnd
    split
    · next hlt => rw [toNat_toUInt32_of_lt hlt]; exact Nat.le_refl _
    · next hge => omega
  have hc : Cover ir slStartPc.toNat (sliceEnd endPc.toNat endPc j).toNat (guards g0 hasG1 g1) :=
    fun i x h1 h2 h3 => h i x h1 (Nat.lt_of_lt_of_le h2 he) h3
  unfold finishGuardedSlicePush
  cases hasG1
  · exact ⟨_, rfl, hc⟩
  · exact ⟨_, rfl, hc⟩

theorem mem_guards {g0 g1 g : Access} {b : Bool} (h : g ∈ guards g0 b g1) :
    g = g0 ∨ (b = true ∧ g = g1) := by
  cases b
  · exact .inl (List.mem_singleton.mp h)
  · rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · exact .inr ⟨rfl, List.mem_singleton.mp h⟩

theorem g0_mem (g0 g1 : Access) (b : Bool) : g0 ∈ guards g0 b g1 := by cases b <;> simp [guards]
theorem g1_mem (g0 g1 : Access) : g1 ∈ guards g0 true g1 := by simp [guards]

/-- `x`'s guard after the slice took `x` in: an implicit guard grows, an explicit one already holds it. -/
def grown (g x : Access) (explicit : Bool) : Access :=
  ⟨g.ws, if !explicit then (g.wr || x.wr) else g.wr, g.base, g.min,
    if !explicit && x.span > g.span then x.span else g.span⟩

theorem grown_old (g x : Access) (e : Bool) : In g (grown g x e) := by
  refine ⟨rfl, rfl, rfl, ?_, fun h => ?_⟩
  · show g.span ≤ (if _ then x.span else g.span)
    split
    · next h => exact UInt32.le_of_lt (of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).2)
    · exact UInt32.le_refl _
  · show (if _ then _ else _) = true
    cases e <;> simp [h]

theorem grown_new {g x : Access} {e : Bool} (h1 : (x.ws == g.ws) = true)
    (h2 : ((x.base == g.base && x.min == g.min) &&
      (!e || ((!x.wr || g.wr) && decide (x.span ≤ g.span)))) = true) : In x (grown g x e) := by
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨hb, hm⟩, he⟩ := h2
  refine ⟨beq_iff_eq.mp h1, beq_iff_eq.mp hb, beq_iff_eq.mp hm, ?_, fun h => ?_⟩
  · show x.span ≤ (if _ then x.span else g.span)
    split
    · exact UInt32.le_refl _
    · next hn =>
      cases e
      · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hn
        exact UInt32.not_lt.mp hn
      · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at he
        exact he.2
  · show (if _ then _ else _) = true
    cases e
    · simp [h]
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, h, Bool.false_or] at he
      simpa using he.1

theorem winInfo_24 {j : Nat} (h : (IrOpView.byte0 (rawLoAt ir j) == 24) = true) :
    winInfo ir j = none ∧ defMask (rawLoAt ir j) = 0 := by
  have h' := beq_iff_eq.mp h
  constructor
  · unfold winInfo fastWinInfoRawCPS
    simp only [h']
    rfl
  · show (planner_const% rawDefMaskOf) _ = _
    delta_planner rawDefMaskOf
    simp only [h']
    rfl

theorem or_zero_mask (m : UInt16) : m ||| 0 = m := by
  apply UInt16.toBitVec_inj.mp; simp

/-! What one operation does to the invariant, by the window it uses. -/

section Take

variable {sl j : Nat} {g0 g1 x : Access} {hasG1 e : Bool} {mask : UInt16}

theorem grow0 (g0 g1 x : Access) (hasG1 e : Bool) : ∀ g ∈ guards g0 hasG1 g1,
    ∃ g' ∈ guards (grown g0 x e) hasG1 g1, In g g' := by
  intro g hg
  rcases mem_guards hg with rfl | ⟨hb, rfl⟩
  · exact ⟨_, g0_mem .., grown_old _ x e⟩
  · subst hb; exact ⟨_, g1_mem .., In.refl _⟩

theorem grow1 (g0 g1 x : Access) (e : Bool) : ∀ g ∈ guards g0 true g1,
    ∃ g' ∈ guards g0 true (grown g1 x e), In g g' := by
  intro g hg
  rcases mem_guards hg with rfl | ⟨-, rfl⟩
  · exact ⟨_, g0_mem .., In.refl _⟩
  · exact ⟨_, g1_mem .., grown_old _ x e⟩

theorem growN (g0 g1 x : Access) : ∀ g ∈ guards g0 false g1, ∃ g' ∈ guards g0 true x, In g g' :=
  fun g hg => ⟨g0, g0_mem .., by rw [(mem_guards hg).resolve_right (by simp)]; exact In.refl _⟩

theorem take0_cov (h : Inv ir sl j (guards g0 hasG1 g1) mask) (hw : winInfo ir j = some x)
    (hn : In x (grown g0 x e)) :
    Cover ir sl (j + rawStrideOf (rawLoAt ir j)) (guards (grown g0 x e) hasG1 g1) :=
  h.cover (grow0 g0 g1 x hasG1 e) fun y hy => by
    rw [hw] at hy; cases hy
    exact ⟨_, g0_mem .., hn, h.free g0 (g0_mem ..)⟩

theorem take0_inv (h : Inv ir sl j (guards g0 hasG1 g1) mask) (hw : winInfo ir j = some x)
    (hn : In x (grown g0 x e)) (hd : hasReg (defMask (rawLoAt ir j)) g0.base = false)
    (hd1 : hasG1 = true → hasReg (defMask (rawLoAt ir j)) g1.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) (guards (grown g0 x e) hasG1 g1)
      (mask ||| defMask (rawLoAt ir j)) := by
  refine h.step (grow0 g0 g1 x hasG1 e) (fun y hy => ?_) (fun g' hg' => ?_) (fun g' hg' => ?_)
  · rw [hw] at hy; cases hy
    exact ⟨_, g0_mem .., hn⟩
  · rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
    · exact .inl ⟨g0, g0_mem .., rfl⟩
    · subst hb; exact .inl ⟨_, g1_mem .., rfl⟩
  · rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
    · exact hd
    · exact hd1 hb

theorem take1_cov (h : Inv ir sl j (guards g0 true g1) mask) (hw : winInfo ir j = some x)
    (hn : In x (grown g1 x e)) :
    Cover ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true (grown g1 x e)) :=
  h.cover (grow1 g0 g1 x e) fun y hy => by
    rw [hw] at hy; cases hy
    exact ⟨_, g1_mem .., hn, h.free g1 (g1_mem ..)⟩

theorem take1_inv (h : Inv ir sl j (guards g0 true g1) mask) (hw : winInfo ir j = some x)
    (hn : In x (grown g1 x e)) (hd : hasReg (defMask (rawLoAt ir j)) g0.base = false)
    (hd1 : hasReg (defMask (rawLoAt ir j)) g1.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true (grown g1 x e))
      (mask ||| defMask (rawLoAt ir j)) := by
  refine h.step (grow1 g0 g1 x e) (fun y hy => ?_) (fun g' hg' => ?_) (fun g' hg' => ?_)
  · rw [hw] at hy; cases hy
    exact ⟨_, g1_mem .., hn⟩
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem .., rfl⟩
    · exact .inl ⟨g1, g1_mem .., rfl⟩
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact hd
    · exact hd1

theorem takeN_cov (h : Inv ir sl j (guards g0 false g1) mask) (hw : winInfo ir j = some x)
    (hm : hasReg mask x.base = false) :
    Cover ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true x) :=
  h.cover (growN g0 g1 x) fun y hy => by
    rw [hw] at hy; cases hy
    refine ⟨_, g1_mem .., In.refl _, fun i hi hlt => ?_⟩
    cases hc : hasReg (defMask (rawLoAt ir i)) x.base with
    | false => rfl
    | true => rw [h.mask _ i hi hlt hc] at hm; cases hm

/-- A second window `x`, whose base register nothing wrote, joins at `j`. -/
theorem takeN_inv (h : Inv ir sl j (guards g0 false g1) mask)
    (hw : ∀ y, winInfo ir j = some y → y = x) (hm : hasReg mask x.base = false)
    (hd : hasReg (defMask (rawLoAt ir j)) g0.base = false)
    (hd1 : hasReg (defMask (rawLoAt ir j)) x.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true x) (mask ||| defMask (rawLoAt ir j)) := by
  refine h.step (growN g0 g1 x) (fun y hy => ?_) (fun g' hg' => ?_) (fun g' hg' => ?_)
  · rw [hw y hy]
    exact ⟨_, g1_mem .., In.refl _⟩
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact .inl ⟨_, g0_mem _ g1 false, rfl⟩
    · exact .inr hm
  · rcases mem_guards hg' with rfl | ⟨-, rfl⟩
    · exact hd
    · exact hd1

theorem skip_inv (h : Inv ir sl j (guards g0 hasG1 g1) mask) (hw : winInfo ir j = none)
    (hd : hasReg (defMask (rawLoAt ir j)) g0.base = false)
    (hd1 : hasG1 = true → hasReg (defMask (rawLoAt ir j)) g1.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 hasG1 g1) (mask ||| defMask (rawLoAt ir j)) := by
  refine h.step (fun g hg => ⟨g, hg, In.refl g⟩) (fun y hy => by rw [hw] at hy; cases hy)
    (fun g' hg' => .inl ⟨g', hg', rfl⟩) (fun g' hg' => ?_)
  rcases mem_guards hg' with rfl | ⟨hb, rfl⟩
  · exact hd
  · exact hd1 hb

/-- A `checkedWindow` slot names the second window. -/
theorem explicit_inv (h : Inv ir sl j (guards g0 false g1) mask)
    (ht : (IrOpView.byte0 (rawLoAt ir j) == 24) = true) (hm : hasReg mask x.base = false) :
    Inv ir sl (j + rawStrideOf (rawLoAt ir j)) (guards g0 true x) mask := by
  obtain ⟨hnone, hzero⟩ := winInfo_24 ht
  have := takeN_inv (x := x) h (fun y hy => by rw [hnone] at hy; cases hy) hm
    (by rw [hzero]; exact hasReg_zero _) (by rw [hzero]; exact hasReg_zero _)
  rwa [hzero, or_zero_mask] at this

end Take

theorem or_split {a b c : Bool} (h : ¬ (a || (b && c)) = true) : a = false ∧ (b = true → c = false) := by
  cases a <;> cases b <;> simp_all

theorem or_split' {a c : Bool} (h : ¬ (a || c) = true) : a = false ∧ c = false := by
  cases a <;> simp_all

theorem and_split {a b c : Bool} (h : (!a && b && !c) = true) : a = false ∧ c = false := by
  cases a <;> cases c <;> simp_all

set_option maxHeartbeats 800000 in
theorem loop_cov (ir : PackedIrProg) (endPc slStartPc slCuBefore myDeopt : UInt32)
    (sls : Array MachSlice) :
    ∀ (fuel j : Nat) (s0 : UInt8) (p0 : Bool) (b0 : Reg) (m0 : Int32) (n0 : UInt32) (g0E hasG1 : Bool)
      (s1 : UInt8) (p1 : Bool) (b1 : Reg) (m1 : Int32) (n1 : UInt32) (g1E : Bool) (mask : UInt16)
      (c0 c1 : Bool) (cu : UInt32),
      Inv ir slStartPc.toNat j (guards ⟨s0, p0, b0, m0, n0⟩ hasG1 ⟨s1, p1, b1, m1, n1⟩) mask →
      OutCov ir sls (buildGuardedSliceLoop ir endPc.toNat endPc slStartPc slCuBefore myDeopt sls fuel j
        s0 p0 b0 m0 n0 g0E hasG1 s1 p1 b1 m1 n1 g1E mask c0 c1 cu)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => finish_cov h.cov
  | fuel + 1, j, s0, p0, b0, m0, n0, g0E, hasG1, s1, p1, b1, m1, n1, g1E, mask, c0, c1, cu, h => by
    unfold buildGuardedSliceLoop
    dsimp +zetaHave
    split
    rotate_left
    · exact finish_cov h.cov
    split
    · exact finish_cov h.cov
    split
    · rename_i htag
      split
      · rename_i hc
        obtain ⟨h1, h3⟩ := and_split hc
        subst h1
        exact loop_cov ir endPc slStartPc slCuBefore myDeopt sls fuel _ _ _ _ _ _ _ true _ _ _ _ _ _ _ _ _
          _ (explicit_inv h htag h3)
      · exact finish_cov h.cov
    split
    · exact finish_cov h.cov
    rw [cps_eq]
    cases hw : winInfo ir j with
    | none =>
      dsimp only
      split
      · exact finish_cov h.cov
      · rename_i hc
        obtain ⟨h1, h2⟩ := or_split hc
        obtain ⟨-, h1⟩ := or_split' (by rw [h1]; decide)
        exact loop_cov ir endPc slStartPc slCuBefore myDeopt sls fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (skip_inv h hw h1 h2)
    | some x =>
      dsimp only
      split
      · rename_i hws
        split
        · rename_i hc
          have hn := grown_new (g := ⟨s0, p0, b0, m0, n0⟩) hws hc
          split
          · exact finish_cov (g0 := grown _ x g0E) (take0_cov h hw hn)
          · rename_i hd
            obtain ⟨h1, h2⟩ := or_split hd
            exact loop_cov ir endPc slStartPc slCuBefore myDeopt sls fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ (take0_inv h hw hn h1 h2)
        · exact finish_cov h.cov
      split
      · rename_i hws
        rw [Bool.and_eq_true] at hws
        obtain ⟨hb, hws⟩ := hws
        subst hb
        split
        · rename_i hc
          have hn := grown_new (g := ⟨s1, p1, b1, m1, n1⟩) hws hc
          split
          · exact finish_cov (g1 := grown _ x g1E) (take1_cov h hw hn)
          · rename_i hd
            obtain ⟨h1, h2⟩ := or_split' hd
            exact loop_cov ir endPc slStartPc slCuBefore myDeopt sls fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ (take1_inv h hw hn h1 h2)
        · exact finish_cov h.cov
      split
      · rename_i hc
        obtain ⟨h1, h3⟩ := and_split hc
        subst h1
        split
        · exact finish_cov (hasG1 := true) (g1 := x) (takeN_cov h hw h3)
        · rename_i hd
          obtain ⟨h1, h2⟩ := or_split' hd
          exact loop_cov ir endPc slStartPc slCuBefore myDeopt sls fuel _ _ _ _ _ _ _ true _ _ _ _ _ _ _ _ _
            _ (takeN_inv h (fun y hy => by rw [hw] at hy; exact (Option.some.inj hy).symm) h3 h1 h2)
      · exact finish_cov h.cov

end Loop

#trjitt_verify_axioms cps_eq
#trjitt_verify_axioms Inv.step
#trjitt_verify_axioms finish_cov
#trjitt_verify_axioms loop_cov

end Trjitt.Backend.MachPlanWindowProofs
