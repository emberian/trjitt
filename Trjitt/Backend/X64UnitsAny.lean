import Trjitt.Backend.X64ShortRun

/-!
# The guest behind a richer one

`PPath.poorer` for any number of units: the guest `st` takes the path of `st.atCu b`, or its own units end on the way. `PPath.exact`: what a path costs is what
the units lose, and never more than there were.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64HostOracle (HostSide)
open Trjitt.Backend.X64ColdMacro (HaltsAt)

variable {ir : PackedIrProg} {sys : SyscallHandler} {st t : PackedIrState} {b : Int64} {c : Nat}

theorem toInt_sub_nat {a : Int64} {n : Nat} (h : (n : Int) ≤ a.toInt) : (a - Int64.ofInt (n : Int)).toInt = a.toInt - n := int64_sub_nat_toInt_exact a n h

private theorem big : 256 ≤ (1024 : Int64).toInt := by decide

theorem not_nonpos {a : Int64} (h : 0 < a.toInt) : ¬ a ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega

theorem Took.not_dry (h : Took ir sys c st t) {vm : VmState} (hd : Dry vm (stepPackedIr ir sys st)) : False := by
  obtain ⟨v, h1, -⟩ := hd
  rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> rcases h1 with h1 | ⟨_, _, h1⟩ <;> (rw [h] at h1; cases h1)

/-- **What a step costs**: it is covered by the units, and they are less by it. -/
theorem Took.exact (P : Plain ir st) (h : Took ir sys c st t) : 1 ≤ c ∧ (c : Int) ≤ st.vm.cu.toInt ∧ t.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧
    t.vm.cu.toInt = st.vm.cu.toInt - c := by
  have hv : 0 < st.vm.cu.toInt := by
    by_cases h0 : st.vm.cu ≤ 0
    · have := stepPackedIr_cu_le_zero ir sys st h0
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at this; cases this)
    · rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h0; omega
  suffices h : 1 ≤ c ∧ (c : Int) ≤ st.vm.cu.toInt ∧ t.vm.cu = st.vm.cu - Int64.ofInt (c : Int) from
    ⟨h.1, h.2.1, h.2.2, by rw [h.2.2, toInt_sub_nat h.2.1]⟩
  have key := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv big
  generalize stepPackedIr ir sys (st.atCu 1024) = o at key
  cases o with
  | cont u =>
    obtain ⟨-, k⟩ := key
    rcases h with ⟨h, rfl⟩ | ⟨_, h, -⟩ <;> rw [h] at k <;> cases k
    exact ⟨Nat.le_refl 1, by omega, rfl⟩
  | contSpan d u sv =>
    obtain ⟨h1, -, -, k3, k4⟩ := key
    by_cases hc : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨sv', k⟩ := k3 hc
      rcases h with ⟨h, -⟩ | ⟨_, h, hc1⟩
      · rw [h] at k; cases k
      · rw [h] at k
        injection k with e1 e2 _
        subst e2
        have e : c = d + 1 := by omega
        subst e
        exact ⟨by omega, hc, rfl⟩
    · exact (Took.not_dry h (k4 (by omega))).elim
  | halt code u => rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at key; cases key.2)
  | haltSpan d code u sv =>
    obtain ⟨-, -, k3, k4⟩ := key
    by_cases hc : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨sv', k⟩ := k3 hc
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at k; cases k)
    · exact (Took.not_dry h (k4 (by omega))).elim

/-- **A step of the guest with other units, seen from the guest itself.** -/
theorem Took.poorer_any (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (h : Took ir sys c (st.atCu b) t) :
    ((c : Int) ≤ st.vm.cu.toInt ∧ Took ir sys c st (t.atCu (st.vm.cu - Int64.ofInt (c : Int)))) ∨ (st.vm.cu.toInt < c ∧ Dry st.vm (stepPackedIr ir sys st)) := by
  have P' : Plain ir (st.atCu b) := ⟨P.lt, P.cold, P.quiet⟩
  obtain ⟨c1, c2, c3, -⟩ := Took.exact P' h
  have c2 : (c : Int) ≤ b.toInt := c2
  have k1 := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv big
  have k2 := step_poorer (sys := sys) (st := st.atCu b) (b := 1024) P'.lt P'.cold P'.quiet (by show 0 < b.toInt; omega) big
  change Poorer _ _ _ _ (stepPackedIr ir sys (st.atCu 1024)) at k2
  generalize stepPackedIr ir sys (st.atCu 1024) = o at k1 k2
  cases o with
  | cont u =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, -⟩
    · have := k2.2; rw [h] at this; cases this
      exact .inl ⟨by omega, .inl ⟨k1.2, rfl⟩⟩
    · have := k2.2; rw [h] at this; cases this
  | contSpan d u sv =>
    obtain ⟨h1, -, -, k3, k4⟩ := k2
    obtain ⟨-, -, -, j3, j4⟩ := k1
    by_cases hc : ((d + 1 : Nat) : Int) ≤ b.toInt
    · obtain ⟨sv', k⟩ := k3 hc
      rcases h with ⟨h, -⟩ | ⟨_, h, hc1⟩
      · rw [h] at k; cases k
      · rw [h] at k
        injection k with e1 e2 _
        subst e2
        have e : c = d + 1 := by omega
        subst e
        by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
        · obtain ⟨sv2, j⟩ := j3 ha
          exact .inl ⟨ha, .inr ⟨sv2, j, by omega⟩⟩
        · exact .inr ⟨by omega, j4 (by omega)⟩
    · exact (Took.not_dry h (k4 (by show b.toInt < _; omega))).elim
  | halt code u => rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (have := k2.2; rw [h] at this; cases this)
  | haltSpan d code u sv =>
    obtain ⟨-, -, k3, k4⟩ := k2
    by_cases hc : ((d + 1 : Nat) : Int) ≤ b.toInt
    · obtain ⟨sv', k⟩ := k3 hc
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at k; cases k)
    · exact (Took.not_dry h (k4 (by show b.toInt < _; omega))).elim

/-- **What a path costs.** -/
theorem PPath.exact {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) :
    t.vm.cu.toInt = s.vm.cu.toInt - n ∧ (1 ≤ n → 0 ≤ t.vm.cu.toInt) := by
  induction p with
  | refl => exact ⟨by omega, fun h => absurd h (by decide)⟩
  | @step c n s s' s'' P l h p ih =>
    obtain ⟨h1, h2, -, h4⟩ := Took.exact P h
    refine ⟨by rw [ih.1, h4]; omega, fun _ => ?_⟩
    by_cases hn : 1 ≤ n
    · exact ih.2 hn
    · have := ih.1; omega

/-- **A path of the guest with other units, seen from the guest itself**: it takes it to the end, or its units end on the way. -/
theorem PPath.poorer_any {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : ∀ {st : PackedIrState} {b : Int64}, s = st.atCu b →
    0 ≤ st.vm.cu.toInt →
    ((n : Int) ≤ st.vm.cu.toInt ∧ PPath ir sys n st (t.atCu (st.vm.cu - Int64.ofInt (n : Int)))) ∨ (st.vm.cu.toInt < n ∧ Spent ir sys st) := by
  induction p with
  | refl s =>
    intro st b hs h0
    subst hs
    refine .inl ⟨h0, ?_⟩
    rw [ofInt_none]; exact .refl _
  | @step c n s s' s'' P l h p ih =>
    intro st b hs h0
    subst hs
    have P' : Plain ir st := ⟨P.lt, P.cold, P.quiet⟩
    obtain ⟨c1, -, c3, -⟩ := Took.exact P h
    by_cases hz : st.vm.cu.toInt = 0
    · exact .inr ⟨by omega, .of_zero (Int64.toInt_inj.mp (by rw [hz]; rfl))⟩
    rcases Took.poorer_any P' (by omega) h with ⟨k3, k4⟩ | ⟨k3, k4⟩
    · have hv := toInt_sub_nat k3
      have hs' : s' = (s'.atCu (st.vm.cu - Int64.ofInt (c : Int))).atCu (b - Int64.ofInt (c : Int)) := by
        rw [show b - Int64.ofInt (c : Int) = s'.vm.cu from c3.symm]; rfl
      rcases ih hs' (by show 0 ≤ (st.vm.cu - _).toInt; omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1 : (n : Int) ≤ (st.vm.cu - Int64.ofInt (c : Int)).toInt := h1
        refine .inl ⟨by omega, .step P' l k4 ?_⟩
        rw [← ofInt_add]; exact h2
      · have h1 : (st.vm.cu - Int64.ofInt (c : Int)).toInt < (n : Int) := h1
        exact .inr ⟨by omega, .later k4 (Took.side P' (not_nonpos (by omega)) k4) h2⟩
    · exact .inr ⟨by omega, .of_dry k4⟩

/-- **A halt of a guest that is no poorer, seen from the guest itself**: the same with its own units, or it ran out before. -/
theorem HaltsAt.poorer_any {code : ExitCode} {vm : VmState} (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (hb : st.vm.cu.toInt ≤ b.toInt)
    (h : HaltsAt ir sys code vm (st.atCu b)) :
    (0 ≤ vm.cu.toInt - (b.toInt - st.vm.cu.toInt) ∧
      HaltsAt ir sys code { vm with cu := Int64.ofInt (vm.cu.toInt - (b.toInt - st.vm.cu.toInt)) } st) ∨
    (vm.cu.toInt - (b.toInt - st.vm.cu.toInt) < 0 ∧ Spent ir sys st) := by
  by_cases hq : b = st.vm.cu
  · subst hq
    have e : st.atCu st.vm.cu = st := rfl
    rw [e] at h
    by_cases h0 : 0 ≤ vm.cu.toInt
    · refine .inl ⟨by omega, ?_⟩
      rw [show vm.cu.toInt - (st.vm.cu.toInt - st.vm.cu.toInt) = vm.cu.toInt by omega, Int64.ofInt_toInt]
      exact h
    · exfalso
      have k := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv big
      have dry : Dry st.vm (stepPackedIr ir sys st) → 0 ≤ vm.cu.toInt := fun ⟨v, h1, h2, _⟩ => by
        have e : v = vm := by
          rcases h with h | ⟨_, _, h⟩ <;> rcases h1 with h1 | ⟨_, _, h1⟩ <;> (rw [h] at h1; cases h1) <;> rfl
        rw [← e, h2]; decide
      generalize stepPackedIr ir sys (st.atCu 1024) = o at k
      cases o with
      | cont u => rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k.2)
      | contSpan d u sv =>
        obtain ⟨-, -, -, j3, j4⟩ := k
        by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
        · obtain ⟨_, j⟩ := j3 ha; rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at j; cases j)
        · exact h0 (dry (j4 (by omega)))
      | halt c u =>
        rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k.2)
        have := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
        have e : (st.vm.cu - 1).toInt = st.vm.cu.toInt - (1 : Nat) := this
        exact h0 (by show 0 ≤ (st.vm.cu - 1).toInt; omega)
      | haltSpan d c u sv =>
        obtain ⟨-, -, j3, j4⟩ := k
        by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
        · obtain ⟨_, j⟩ := j3 ha
          rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at j; cases j)
          have := toInt_sub_nat ha
          exact h0 (by show 0 ≤ (st.vm.cu - Int64.ofInt ((d + 1 : Nat) : Int)).toInt; omega)
        · exact h0 (dry (j4 (by omega)))
  have hlt : st.vm.cu.toInt < b.toInt := by
    rcases Int.lt_or_eq_of_le hb with h | h
    · exact h
    · exact absurd (Int64.toInt_inj.mp h.symm) hq
  have P' : Plain ir (st.atCu b) := ⟨P.lt, P.cold, P.quiet⟩
  have k1 := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv big
  have k2 := step_poorer (sys := sys) (st := st.atCu b) (b := 1024) P'.lt P'.cold P'.quiet (by show 0 < b.toInt; omega) big
  change Poorer _ b _ _ (stepPackedIr ir sys (st.atCu 1024)) at k2
  have hm := st.vm.cu.toInt_lt
  -- the units of the halt, from those of the richer guest
  have back : ∀ {n : Nat}, (n : Int) ≤ st.vm.cu.toInt → Int64.ofInt ((b - Int64.ofInt (n : Int)).toInt - (b.toInt - st.vm.cu.toInt)) = st.vm.cu - Int64.ofInt (n : Int) := by
    intro n hn
    apply Int64.toInt_inj.mp
    rw [toInt_sub_nat (a := b) (by omega), toInt_sub_nat hn, Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega
  have dry : ∀ {n : Nat}, st.vm.cu.toInt < n → Dry st.vm (stepPackedIr ir sys st) → Dry (st.atCu b).vm (stepPackedIr ir sys (st.atCu b)) →
      vm.cu.toInt - (b.toInt - st.vm.cu.toInt) < 0 ∧ Spent ir sys st := fun _ h1 ⟨v, h2, h3, _⟩ => by
    have e : v = vm := by
      rcases h with h | ⟨_, _, h⟩ <;> rcases h2 with h2 | ⟨_, _, h2⟩ <;> (rw [h] at h2; cases h2) <;> rfl
    have : vm.cu.toInt = 0 := by rw [← e, h3]; rfl
    exact ⟨by omega, .of_dry h1⟩
  generalize stepPackedIr ir sys (st.atCu 1024) = o at k1 k2
  cases o with
  | cont u => rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k2; cases k2.2)
  | contSpan d u sv =>
    obtain ⟨-, -, -, k3, k4⟩ := k2
    obtain ⟨-, -, -, -, j4⟩ := k1
    by_cases hc : ((d + 1 : Nat) : Int) ≤ b.toInt
    · obtain ⟨_, k⟩ := k3 hc; rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k)
    · exact .inr (dry (n := d + 1) (by omega) (j4 (by omega)) (k4 (by omega)))
  | halt c u =>
    have e1 : (b - 1).toInt = b.toInt - (1 : Nat) := int64_sub_nat_toInt_exact b 1 (by omega)
    rcases h with h | ⟨_, _, h⟩ <;> (have k := k2.2; rw [h] at k; cases k)
    refine .inl ⟨by show 0 ≤ (b - 1).toInt - _; omega, .now ?_⟩
    rw [k1.2]
    exact congrArg (fun x => PackedStepOutcome.halt code { u with cu := x }) (back (n := 1) (by omega)).symm
  | haltSpan d c u sv =>
    obtain ⟨-, -, k3, k4⟩ := k2
    obtain ⟨-, -, j3, j4⟩ := k1
    by_cases hc : ((d + 1 : Nat) : Int) ≤ b.toInt
    · obtain ⟨_, k⟩ := k3 hc
      rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k)
      have e1 := toInt_sub_nat hc
      by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
      · obtain ⟨sv2, j⟩ := j3 ha
        refine .inl ⟨by show 0 ≤ (b - Int64.ofInt ((d + 1 : Nat) : Int)).toInt - _; omega, .span d sv2 ?_⟩
        rw [j]
        exact congrArg (fun x => PackedStepOutcome.haltSpan d code { u with cu := x } sv2) (back ha).symm
      · exact .inr ⟨by show (b - Int64.ofInt ((d + 1 : Nat) : Int)).toInt - _ < 0; omega, .of_dry (j4 (by omega))⟩
    · exact .inr (dry (n := d + 1) (by omega) (j4 (by omega)) (k4 (by omega)))

/-- **The guest itself runs out at a slot where the meter ends.** -/
theorem Short.spent_any (P : Plain ir st) (h0 : 0 ≤ st.vm.cu.toInt) (hb : st.vm.cu.toInt ≤ b.toInt)
    (h : Short ir sys (b.toInt - st.vm.cu.toInt) (st.atCu b)) : Spent ir sys st := by
  by_cases hz : st.vm.cu.toInt = 0
  · exact .of_zero (Int64.toInt_inj.mp (by rw [hz]; rfl))
  rcases h with h | ⟨c, t, h, ht⟩ | ⟨code, vm, h, ht⟩
  · have h : b.toInt - 1 - (b.toInt - st.vm.cu.toInt) < 0 := h
    omega
  · obtain ⟨-, -, -, k⟩ := Took.exact (st := st.atCu b) ⟨P.lt, P.cold, P.quiet⟩ h
    have k : t.vm.cu.toInt = b.toInt - c := k
    rcases Took.poorer_any P (by omega) h with ⟨k3, -⟩ | ⟨-, k4⟩
    · omega
    · exact .of_dry k4
  · rcases HaltsAt.poorer_any P (by omega) hb h with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1

/-- No call and no return lies on a path. -/
theorem PPath.frames {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : t.vm.frames = s.vm.frames := by
  induction p with
  | refl => rfl
  | @step c n s s' s'' P l h _ ih =>
    obtain ⟨h1, h2, -⟩ := Took.exact P h
    have k := stepOpView_nonCall_preserves_frames_and_cold ir sys (ir.getSlot s.vm.pc) (st := { s with coldMidBlock := false }) (st' := s') rfl
      l.1 l.2.1 l.2.2.1 l.2.2.2
    have e := Arm64SliceSim.stepPackedIr_hot (sys := sys) (not_nonpos (by omega)) P.lt P.cold rfl
    refine ih.trans ?_
    rcases h with ⟨h, -⟩ | ⟨_, h, -⟩
    · rw [e] at h; exact (k.1 h).2
    · rw [e] at h; exact (k.2 _ _ h).2

#trjitt_verify_axioms Took.exact
#trjitt_verify_axioms PPath.poorer_any
#trjitt_verify_axioms HaltsAt.poorer_any
#trjitt_verify_axioms Short.spent_any

end Trjitt.Backend.X64ProgramSim
