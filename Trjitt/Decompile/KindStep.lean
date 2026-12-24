-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindRel
import Trjitt.Decompile.Memory

/-!
# One instruction, and the graph's operation for it

`StepAlu`, `StepLoad`, `StepStore`: what `kstep` accepts as settled, or as the node's next operation, is what the instruction
does. The program's state goes on as the certificate's does, and the graph's values and memory with it; or both fail. So the lemmas serve
both ways: what the graph says of the program, and what code that was written for a graph says of it.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-! ## Arithmetic -/

theorem fold_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {a b x : Vl} {n : Nat} (ρ : Vals) (h : fold ver w32 imm op a b = some x)
    (ha : a.ok n = true) (hb : b.ok n = true) : x.ok n = true ∧ aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some (x.ev ρ) := by
  unfold fold at h
  split at h
  · cases h; exact ⟨hb, by cases imm <;> simp [aluV, evalAlu64]⟩
  · cases h; exact ⟨rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
  · cases h; exact ⟨ha, by simp [aluV, evalAlu64, Vl.ev, UInt64.add_assoc]⟩
  · cases h
    refine ⟨hb, ?_⟩
    simp only [aluV, Bool.false_eq_true, ↓reduceIte, evalAlu64, Vl.ev]
    congr 1
    rw [UInt64.add_comm, UInt64.add_assoc]
  · split at h
    · cases h
    · rename_i hi
      cases h
      refine ⟨ha, ?_⟩
      simp only [aluV, Bool.false_eq_true, ↓reduceIte, evalAlu64, Vl.ev, ite_eq_right hi, Option.some.injEq]
      apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
  · split at h
    · rename_i hi
      obtain ⟨rfl, rfl⟩ := hi
      cases h
      refine ⟨rfl, ?_⟩
      simp only [aluV, Bool.false_eq_true, ↓reduceIte, evalAlu64, Vl.ev, Bool.false_and, Option.some.injEq]
      apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
    · cases h
  · rename_i a b
    rw [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨rfl, hy⟩
  · cases h

/-- What was known stays known when variables are added. -/
def Grows (ρ ρ' : Vals) : Prop := ∀ x : Vl, x.ok ρ.size = true → x.ok ρ'.size = true ∧ x.ev ρ' = x.ev ρ

theorem Grows.refl (ρ : Vals) : Grows ρ ρ := fun _ h => ⟨h, rfl⟩
theorem Grows.push (ρ : Vals) (z : UInt64) : Grows ρ (ρ.push z) := fun _ h => ⟨Vl.ok_mono h (by simp), Vl.ev_push h z⟩

theorem sameAlu_sound {ver : Version} {w32 imm imm' : Bool} {op : AluOp} {a b a' b' : Vl} (h : sameAlu ver op imm a b imm' a' b' = true) (ρ : Vals) :
    aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = aluV ver w32 imm' op (a'.ev ρ) (b'.ev ρ) := by
  unfold sameAlu at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have flag : ∀ x y, (!ver.enablePqr) = true → (op != .uhmul) = true → aluV ver w32 imm op x y = aluV ver w32 imm' op x y := by
    intro x y hv ho
    cases ver <;> first
      | exact absurd hv (by decide)
      | (cases imm <;> cases imm' <;> cases w32 <;> cases op <;> first | rfl | exact absurd ho (by decide))
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨hv, ho⟩, ⟨rfl, rfl⟩ | ⟨⟨hc, rfl⟩, rfl⟩⟩
  · rfl
  · exact flag _ _ hv ho
  · rw [flag _ _ hv ho]
    generalize a.ev ρ = x
    generalize b.ev ρ = y
    cases w32 <;> cases op <;> first
      | exact absurd hc (by decide)
      | simp only [aluV, evalAlu64, evalAlu32, Bool.false_eq_true, ↓reduceIte, UInt64.add_comm x, UInt64.mul_comm x, UInt64.or_comm x, UInt64.and_comm x, UInt64.xor_comm x,
          UInt32.add_comm x.toUInt32, UInt32.mul_comm x.toUInt32, UInt32.or_comm x.toUInt32, UInt32.and_comm x.toUInt32, UInt32.xor_comm x.toUInt32]

theorem calm_sound {op : AluOp} (h : calm op = true) (ver : Version) (w32 imm : Bool) (x y : UInt64) : ∃ v, aluV ver w32 imm op x y = some v := by
  cases op <;> simp only [calm, Bool.false_eq_true] at h <;> cases w32 <;> simp only [aluV, evalAlu64, evalAlu32, Bool.false_eq_true, ↓reduceIte] <;>
    first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)

/-! ## Where addresses are -/

theorem shiftBnd_sound {lo hi l h : Nat} {d y : UInt64} (hs : shiftBnd lo hi d = some (l, h)) (h1 : lo ≤ y.toNat) (h2 : y.toNat ≤ hi) :
    l ≤ (y + d).toNat ∧ (y + d).toNat ≤ h ∧ (y + d).toNat + lo = y.toNat + l := by
  have hy := y.toNat_lt; have hd := d.toNat_lt
  unfold shiftBnd at hs
  rw [UInt64.toNat_add]
  generalize y.toNat = y at *
  generalize d.toNat = d at *
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
  · split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
    · cases hs

theorem findBnd_sound {ρ : Vals} {i : Nat} {c : UInt64} : ∀ {l : List Bnd} {lo hi : Nat}, findBnd i c l = some (lo, hi) → (∀ b ∈ l, BndIs ρ b) →
    ∃ b ∈ l, ∃ c', b.a = .v i c' ∧ shiftBnd b.lo.toNat b.hi.toNat (c - c') = some (lo, hi)
  | [], _, _, h, _ => by cases h
  | b :: l, lo, hi, h, hb => by
    unfold findBnd at h
    split at h
    · rename_i j c' hj
      split at h
      · rename_i e; subst e
        exact ⟨b, List.mem_cons_self, c', hj, h⟩
      · obtain ⟨b', hm, r⟩ := findBnd_sound h fun b hb' => hb b (List.mem_cons_of_mem _ hb')
        exact ⟨b', List.mem_cons_of_mem _ hm, r⟩
    · obtain ⟨b', hm, r⟩ := findBnd_sound h fun b hb' => hb b (List.mem_cons_of_mem _ hb')
      exact ⟨b', List.mem_cons_of_mem _ hm, r⟩

theorem span_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {l h : Nat} (hs : σ.span a = some (l, h)) : l ≤ (a.ev ρ).toNat ∧ (a.ev ρ).toNat ≤ h := by
  cases a with
  | k c => simp only [KSt.span, Option.some.injEq, Prod.mk.injEq] at hs; simp only [Vl.ev]; omega
  | v i c =>
    obtain ⟨b, hm, c', ha, hs⟩ := findBnd_sound hs hb
    have hB := hb b hm
    have h1 := hB.lo; have h2 := hB.hi
    rw [ha, UInt64.le_iff_toNat_le] at h1 h2
    have := shiftBnd_sound hs h1 h2
    have e : (Vl.v i c').ev ρ + (c - c') = (Vl.v i c).ev ρ := by
      simp only [Vl.ev]; rw [UInt64.add_assoc, UInt64.add_comm c', UInt64.sub_add_cancel]
    rw [e] at this
    exact ⟨this.1, this.2.1⟩

/-- A range that a value is in. -/
theorem bnds_bound {σ : KSt} {ρ : Vals} (h : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {lo hi : UInt64} (ha : a.ok ρ.size = true) (h1 : lo ≤ a.ev ρ) (h2 : a.ev ρ ≤ hi) :
    ∀ b ∈ (σ.bound a lo hi).bnds, BndIs ρ b := by
  have rest : ∀ i, ∀ b ∈ dropBnd i σ.bnds, BndIs ρ b := fun i b hb => h b (List.mem_filter.mp hb).1
  unfold KSt.bound
  split
  · exact h
  · split
    · rename_i l u hs
      obtain ⟨g1, g2⟩ := span_sound h hs
      split
      · exact h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨ha, ?_, ?_⟩
        · dsimp only
          split
          · exact h1
          · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt g1 (UInt64.toNat_lt _))]; exact g1
        · dsimp only
          split
          · exact h2
          · rename_i hu
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_of_not_le hu) (UInt64.toNat_lt _))]; exact g2
      · exact rest _ b hb
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨ha, h1, h2⟩
      · exact rest _ b hb

theorem bound_only (σ : KSt) (a : Vl) (lo hi : UInt64) : σ.bound a lo hi = { σ with bnds := (σ.bound a lo hi).bnds } := by
  unfold KSt.bound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem KRel.bound {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (h : KRel L σ ρ m p) {a : Vl} {lo hi : UInt64} (ha : a.ok ρ.size = true) (h1 : lo ≤ a.ev ρ)
    (h2 : a.ev ρ ≤ hi) : KRel L (σ.bound a lo hi) ρ m p := by
  rw [bound_only]; exact { h with bnds := bnds_bound h.bnds ha h1 h2 }

theorem bound_same (σ : KSt) (a : Vl) (lo hi : UInt64) : (σ.bound a lo hi).n = σ.n ∧ (σ.bound a lo hi).units = σ.units := by
  rw [bound_only]; exact ⟨rfl, rfl⟩

theorem under_same (σ : KSt) (x y : Vl) (d : Nat) : (σ.under x y d).n = σ.n ∧ (σ.under x y d).units = σ.units := by
  unfold KSt.under
  have e : ∀ (τ : KSt) (P : Prop) [Decidable P] (a : Vl) (lo hi : UInt64), τ.n = σ.n ∧ τ.units = σ.units → (if P then τ.bound a lo hi else τ).n = σ.n ∧ (if P then τ.bound a lo hi else τ).units = σ.units := by
    intro τ P _ a lo hi h
    split
    · rw [(bound_same ..).1, (bound_same ..).2]; exact h
    · exact h
  have h1 : (match σ.span y with | some (_, u) => if d ≤ u ∧ u < 2 ^ 64 then σ.bound x 0 (.ofNat (u - d)) else σ | none => σ).n = σ.n ∧
      (match σ.span y with | some (_, u) => if d ≤ u ∧ u < 2 ^ 64 then σ.bound x 0 (.ofNat (u - d)) else σ | none => σ).units = σ.units := by
    split
    · exact e σ _ _ _ _ ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  dsimp only
  split
  · exact e _ _ _ _ _ h1
  · exact h1

theorem u64_lo (x : UInt64) : 0 ≤ x := by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _
theorem u64_hi (x : UInt64) : x ≤ 0xffffffffffffffff := by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _)

theorem bnds_under {σ : KSt} {ρ : Vals} (h : ∀ b ∈ σ.bnds, BndIs ρ b) {x y : Vl} {d : Nat} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true) (hd : (x.ev ρ).toNat + d ≤ (y.ev ρ).toNat) :
    ∀ b ∈ (σ.under x y d).bnds, BndIs ρ b := by
  unfold KSt.under
  have h1 : ∀ b ∈ (match σ.span y with | some (_, u) => if d ≤ u ∧ u < 2 ^ 64 then σ.bound x 0 (.ofNat (u - d)) else σ | none => σ).bnds, BndIs ρ b := by
    split
    · rename_i l u hs
      split
      · rename_i hu
        have := (span_sound h hs).2
        refine bnds_bound h hx (u64_lo _) ?_
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]; omega
      · exact h
    · exact h
  dsimp only
  split
  · rename_i l u hs
    split
    · rename_i hu
      have := (span_sound h hs).1
      refine bnds_bound h1 hy ?_ (u64_hi _)
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hu]; omega
    · exact h1
  · exact h1

theorem under_only (σ : KSt) (x y : Vl) (d : Nat) : σ.under x y d = { σ with bnds := (σ.under x y d).bnds } := by
  unfold KSt.under
  cases σ.span x <;> cases σ.span y <;> dsimp only <;> (repeat' split) <;> first | rfl | exact bound_only .. | (rw [bound_only (σ.bound _ _ _), bound_only σ])

theorem KRel.under {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {x y : Vl} {d : Nat} {p : VmState} (hx : x.ok ρ.size = true) (hy : y.ok ρ.size = true)
    (h : (x.ev ρ).toNat + d ≤ (y.ev ρ).toNat) (hr : KRel L σ ρ m p) : KRel L (σ.under x y d) ρ m p := by
  rw [under_only]; exact { hr with bnds := bnds_under hr.bnds hx hy h }

theorem bnds_signed {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {y : UInt64} (ha : a.ok ρ.size = true) (h : Int64.ofUInt64 y ≤ Int64.ofUInt64 (a.ev ρ)) :
    ∀ b ∈ (σ.signed a y).bnds, BndIs ρ b := by
  unfold KSt.signed
  split
  · rename_i hy
    have key : ∀ x y : BitVec 64, y.toNat < 2 ^ 63 → y.sle x = true → y.toNat ≤ x.toNat ∧ x.toNat ≤ 2 ^ 63 - 1 := by
      intro x y h1 h2
      simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt] at h2
      have := x.isLt
      split at h2 <;> split at h2 <;> omega
    obtain ⟨g1, g2⟩ := key (a.ev ρ).toBitVec y.toBitVec hy (by rw [Int64.le_iff_toBitVec_sle] at h; exact h)
    exact bnds_bound hb ha (UInt64.le_iff_toNat_le.mpr g1) (UInt64.le_iff_toNat_le.mpr g2)
  · exact hb

theorem KRel.signed {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {a : Vl} {y : UInt64} {p : VmState} (ha : a.ok ρ.size = true) (h : Int64.ofUInt64 y ≤ Int64.ofUInt64 (a.ev ρ))
    (hr : KRel L σ ρ m p) : KRel L (σ.signed a y) ρ m p := by
  have e : σ.signed a y = { σ with bnds := (σ.signed a y).bnds } := by
    unfold KSt.signed
    split
    · exact bound_only ..
    · rfl
  rw [e]; exact { hr with bnds := bnds_signed hr.bnds ha h }

theorem bnds_unlike {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {y : UInt64} (ha : a.ok ρ.size = true) (h : a.ev ρ ≠ y) : ∀ b ∈ (σ.unlike a y).bnds, BndIs ρ b := by
  have h : (a.ev ρ).toNat ≠ y.toNat := fun e => h (UInt64.toNat_inj.mp e)
  have := (a.ev ρ).toNat_lt
  unfold KSt.unlike
  split
  · rename_i l u hs
    have g := span_sound hb hs
    split
    · refine bnds_bound hb ha ?_ (u64_hi _)
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
      show (y.toNat + 1) % 2 ^ 64 ≤ _
      omega
    split
    · refine bnds_bound hb ha (u64_lo _) ?_
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 1 ≤ _; omega)]
      show _ ≤ y.toNat - 1
      omega
    · exact hb
  · exact hb

theorem unlike_only (σ : KSt) (a : Vl) (y : UInt64) : σ.unlike a y = { σ with bnds := (σ.unlike a y).bnds } := by
  unfold KSt.unlike; split
  · split
    · exact bound_only ..
    · split
      · exact bound_only ..
      · rfl
  · rfl

theorem unlike_same (σ : KSt) (a : Vl) (y : UInt64) : (σ.unlike a y).n = σ.n ∧ (σ.unlike a y).units = σ.units := by rw [unlike_only]; exact ⟨rfl, rfl⟩

theorem KRel.unlike {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {a : Vl} {y : UInt64} {p : VmState} (ha : a.ok ρ.size = true) (h : a.ev ρ ≠ y) (hr : KRel L σ ρ m p) : KRel L (σ.unlike a y) ρ m p := by
  rw [unlike_only]; exact { hr with bnds := bnds_unlike hr.bnds ha h }

theorem signed_same (σ : KSt) (a : Vl) (y : UInt64) : (σ.signed a y).n = σ.n ∧ (σ.signed a y).units = σ.units := by
  unfold KSt.signed; split
  · exact bound_same ..
  · exact ⟨rfl, rfl⟩

/-! ## The range of a result -/

theorem two_pow_shift {s : UInt64} (h : s < 64) : (s &&& 63) = s ∧ s.toNat < 64 := by
  have hs : s.toNat < 64 := by rw [UInt64.lt_iff_toNat_lt] at h; exact h
  refine ⟨UInt64.toNat_inj.mp ?_, hs⟩
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- What a mask takes away is no more than what it does not have. -/
theorem and_least (x s : UInt64) : x.toNat ≤ (x &&& s).toNat + (2 ^ 64 - 1 - s.toNat) := by
  have h : x = (x &&& s) + (x &&& ~~~s) := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_and, UInt64.toBitVec_not]
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases x.toBitVec[i] <;> cases s.toBitVec[i] <;> rfl
    · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]; cases x.toBitVec[i] <;> cases s.toBitVec[i] <;> rfl
  have h1 : (x &&& ~~~s).toNat ≤ 2 ^ 64 - 1 - s.toNat := by
    rw [UInt64.toNat_and]
    refine Nat.le_trans Nat.and_le_right ?_
    rw [UInt64.toNat_not]; exact Nat.le_refl _
  have h2 : x.toNat = ((x &&& s) + (x &&& ~~~s)).toNat := congrArg UInt64.toNat h
  rw [UInt64.toNat_add] at h2
  have := Nat.mod_le ((x &&& s).toNat + (x &&& ~~~s).toNat) (2 ^ 64)
  omega

theorem reach_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {ver : Version} {w32 imm : Bool} {op : AluOp} {a b : Vl} {l h : Nat} (hx : w32 = false ∨ ver.explicitSignExt = false)
    {z : UInt64} (hz : aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some z) (hr : σ.reach w32 op a b = some (l, h)) : l ≤ z.toNat ∧ z.toNat ≤ h := by
  unfold KSt.reach at hr
  split at hr
  · rename_i h1 h2
    have g1 := span_sound hb h1; have g2 := span_sound hb h2
    split at hr
    · cases hr
      simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · cases hr
  · rename_i h1 h2
    have g1 := span_sound hb h1; have g2 := span_sound hb h2
    split at hr
    · cases hr
      simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      have u := Nat.mul_le_mul g1.2 g2.2
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul g1.1 g2.1, u⟩
    · cases hr
  · rename_i s h1 h2
    have g1 := span_sound hb h1; have g2 := span_sound hb h2
    cases hr
    simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
    subst hz
    have := and_least (a.ev ρ) s
    have e : (Vl.k s).ev ρ = s := rfl
    rw [e] at g2 ⊢
    refine ⟨by omega, Nat.le_min.mpr ⟨?_, ?_⟩⟩ <;> rw [UInt64.toNat_and]
    · exact Nat.le_trans Nat.and_le_left g1.2
    · exact Nat.le_trans Nat.and_le_right g2.2
  · rename_i h2
    have g2 := span_sound hb h2
    cases hr
    simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
    subst hz
    rw [UInt64.toNat_and]
    exact ⟨Nat.zero_le _, Nat.le_trans Nat.and_le_right g2.2⟩
  · rename_i s h1
    have g1 := span_sound hb h1
    split at hr
    · rename_i hs
      cases hr
      obtain ⟨e1, e2⟩ := two_pow_shift hs
      simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Vl.ev, e1] at hz
      subst hz
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt e2, Nat.shiftRight_eq_div_pow]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right g1.2⟩
    · cases hr
  · rename_i s h1
    have g1 := span_sound hb h1
    split at hr
    · rename_i hs
      cases hr
      obtain ⟨e1, e2⟩ := two_pow_shift hs.1
      rw [show (Vl.k s).ev ρ = s from rfl] at hz
      simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, e1] at hz
      subst hz
      have u := Nat.mul_le_mul_right (2 ^ s.toNat) g1.2
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt e2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul_right _ g1.1, u⟩
    · cases hr
  · cases hr
    have hx := hx.resolve_left (by decide)
    simp only [aluV, evalAlu32, ↓reduceIte, hx, Bool.and_false, Bool.false_eq_true, Option.some.injEq] at hz
    subst hz
    rw [UInt32.toNat_toUInt64]
    exact ⟨Nat.zero_le _, Nat.le_pred_of_lt (UInt32.toNat_lt _)⟩
  · cases hr

theorem covers_and {h : Nat} {m x : UInt64} (hc : covers h m = true) (hx : x.toNat ≤ h) : x &&& m = x := by
  unfold covers at hc
  rw [beq_iff_eq] at hc
  have hlt : x.toNat < 2 ^ (h.log2 + 1) := Nat.lt_of_le_of_lt hx Nat.lt_log2_self
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  generalize h.log2 + 1 = k at *
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have := congrArg (·.testBit i) hc
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at this
    rw [this, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

theorem low_small {x : UInt64} (h : x.toNat < 2 ^ 32) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt h

theorem still_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {ver : Version} {w32 imm : Bool} {op : AluOp} {a b x : Vl} (h : σ.still ver w32 op a b = some x) :
    (x = a ∨ x = b) ∧ aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some (x.ev ρ) := by
  unfold KSt.still at h
  split at h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inr rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inr rfl, by simp [aluV, evalAlu64, Vl.ev.eq_1]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inr rfl, by simp [aluV, evalAlu64, Vl.ev.eq_1]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev.eq_1]⟩
    · cases h
  · split at h
    · rename_i hc; subst hc; cases h; exact ⟨.inl rfl, by simp [aluV, evalAlu64, Vl.ev.eq_1]⟩
    · cases h
  · rename_i m
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    split at h
    · rename_i hc; cases h
      exact ⟨.inl rfl, by simp only [aluV, evalAlu64, Bool.false_eq_true, ↓reduceIte, Vl.ev.eq_1]; rw [covers_and hc (span_sound hb hs).2]⟩
    · cases h
  · rename_i m
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    split at h
    · rename_i hc; cases h
      have g := (span_sound hb hs).2
      refine ⟨.inl rfl, ?_⟩
      simp only [aluV, evalAlu32, ↓reduceIte, Vl.ev.eq_1, Option.some.injEq]
      rw [← UInt64.toUInt32_and, covers_and hc.2 g]
      exact low_small (Nat.lt_of_le_of_lt g hc.1)
    · cases h
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    split at h
    · rename_i hc; cases h
      refine ⟨.inr rfl, ?_⟩
      simp only [aluV, evalAlu32, ↓reduceIte, hc.2, Bool.and_false, Bool.false_eq_true, Option.some.injEq]
      exact low_small (Nat.lt_of_le_of_lt (span_sound hb hs).2 hc.1)
    · cases h
  · cases h

/-- What needs no operation is a value that is known, and it is the result. -/
theorem foldIn_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {ver : Version} {w32 imm : Bool} {op : AluOp} {a b x : Vl} {n : Nat} (h : σ.foldIn ver w32 imm op a b = some x)
    (h1 : a.ok n = true) (h2 : b.ok n = true) : x.ok n = true ∧ aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some (x.ev ρ) := by
  unfold KSt.foldIn at h
  split at h
  · rename_i y hf; cases h; exact fold_sound ρ hf h1 h2
  split at h
  · rename_i y hs; cases h
    obtain ⟨g1, g2⟩ := still_sound (imm := imm) hb hs
    exact ⟨by rcases g1 with rfl | rfl <;> assumption, g2⟩
  unfold KSt.lone at h
  split at h
  · cases h
  rename_i hw
  have hw : w32 = false := by simpa using hw
  subst hw
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨l, u⟩, hr, h⟩ := h
  dsimp only at h
  split at h
  · rename_i hc; cases h
    refine ⟨rfl, ?_⟩
    have hcalm : calm op = true := by unfold KSt.reach at hr; split at hr <;> first | rfl | cases hr
    obtain ⟨z, hz⟩ := calm_sound hcalm ver false imm (a.ev ρ) (b.ev ρ)
    obtain ⟨g1, g2⟩ := reach_sound hb (.inl rfl) hz hr
    rw [hz]
    congr 1
    apply UInt64.toNat_inj.mp
    show _ = (UInt64.ofNat u).toNat
    rw [UInt64.toNat_ofNat_of_lt' hc.2]; omega
  · cases h

theorem gain_same (σ : KSt) (w32 : Bool) (op : AluOp) (a b : Vl) : (σ.gain w32 op a b).n = σ.n + 1 ∧ (σ.gain w32 op a b).units = σ.units := by
  unfold KSt.gain
  split
  · split
    · exact bound_same _ _ _ _
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem KRel.gain {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (h : KRel L σ ρ m p) {ver : Version} {w32 imm : Bool} {op : AluOp} {a b : Vl}
    (hx : w32 = false ∨ ver.explicitSignExt = false) {z : UInt64} (hz : aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some z) : KRel L (σ.gain w32 op a b) (ρ.push z) m p := by
  unfold KSt.gain
  split
  · rename_i l u hr
    split
    rotate_left
    · exact h.push z
    rename_i hu
    obtain ⟨g1, g2⟩ := reach_sound h.bnds hx hz hr
    have hn := h.vars
    have e : (Vl.v σ.n 0).ev (ρ.push z) = z := by rw [← hn]; exact Vl.ev_new ρ z
    have := z.toNat_lt
    refine (h.push z).bound (by simp [Vl.ok, hn]) ?_ ?_
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]; exact g1
    · rw [e, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hu]; exact g2
  · exact h.push z

/-- An operation of two operands: the graph goes on with the same result, or both fail. -/
theorem stepAlu_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w32 imm : Bool} {op : AluOp} {d : Reg} {a b : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem}
    (hd : d.toNat < 10) (hs : stepAlu ver σ w32 imm op d a b t = some (σ', t')) (hn : ρ.size = σ.n) :
    (gtree ver t ρ m = none ∧ ∀ x y, Is ρ a x → Is ρ b y → aluV ver w32 imm op x y = none) ∨
    ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x y, Is ρ a x → Is ρ b y → KRel L σ ρ m p → ∃ v, aluV ver w32 imm op x y = some v ∧ KRel L σ' ρ' m (p.setReg d v) := by
  have lost : ∀ t, σ.lose op d t = some (σ', t') → ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x y, Is ρ a x → Is ρ b y → KRel L σ ρ m p → ∃ v, aluV ver w32 imm op x y = some v ∧ KRel L σ' ρ' m (p.setReg d v) := by
    intro t h
    unfold KSt.lose at h
    split at h
    · rename_i hc
      cases h
      refine ⟨ρ, rfl, hn, rfl, .refl ρ, fun p x y _ _ hr => ?_⟩
      obtain ⟨v, hv⟩ := calm_sound hc ver w32 imm x y
      exact ⟨v, hv, hr.setReg (by omega) (fun _ h => nomatch h)⟩
    · cases h
  have mild : ∀ a' b' t, a = some a' → b = some b' → σ.mild ver w32 imm op d a' b' t = some (σ', t') → ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x y, Is ρ a x → Is ρ b y → KRel L σ ρ m p → ∃ v, aluV ver w32 imm op x y = some v ∧ KRel L σ' ρ' m (p.setReg d v) := by
    intro a' b' t ea eb h
    unfold KSt.mild at h
    split at h
    · rename_i v hf
      cases h
      refine ⟨ρ, rfl, hn, rfl, .refl ρ, fun p x y ha hb hr => ?_⟩
      obtain ⟨ha1, ha2⟩ := ha a' ea
      obtain ⟨hb1, hb2⟩ := hb b' eb
      obtain ⟨h1, h2⟩ := foldIn_sound hr.bnds hf ha1 hb1
      exact ⟨v.ev ρ, by rw [ha2, hb2, h2], hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨h1, rfl⟩)⟩
    · exact lost t h
  unfold stepAlu at hs
  split at hs
  · rename_i a b
    split at hs
    · rename_i v hf
      cases hs
      refine .inr ⟨ρ, rfl, hn, rfl, .refl ρ, fun p x y ha hb hr => ?_⟩
      obtain ⟨ha1, ha2⟩ := ha a rfl
      obtain ⟨hb1, hb2⟩ := hb b rfl
      obtain ⟨h1, h2⟩ := fold_sound ρ hf ha1 hb1
      exact ⟨v.ev ρ, by rw [ha2, hb2, h2], hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨h1, rfl⟩)⟩
    · split at hs
      · rename_i w32' imm' op' a' b' t''
        split at hs
        · rename_i hc
          obtain ⟨rfl, rfl, hx, hc⟩ := hc
          cases hs
          have he := sameAlu_sound (w32 := w32) hc ρ
          simp only [gtree, gop]
          rw [← he]
          cases hz : aluV ver w32 imm op (a.ev ρ) (b.ev ρ) with
          | none => exact .inl ⟨rfl, fun x y ha hb => by rw [(ha a rfl).2, (hb b rfl).2, hz]⟩
          | some z =>
            obtain ⟨g1, g2⟩ := gain_same σ w32 op a b
            refine .inr ⟨ρ.push z, rfl, by simp [KSt.set, g1, hn], by simp [KSt.set, g2], .push ρ z, fun p x y ha hb hr => ?_⟩
            exact ⟨z, by rw [(ha a rfl).2, (hb b rfl).2, hz], (hr.gain hx hz).setReg (by omega) (Is.new z hr.vars)⟩
        · exact .inr (mild _ _ _ rfl rfl hs)
      · split at hs
        · cases hs
        · exact .inr (mild _ _ _ rfl rfl hs)
      · exact .inr (mild _ _ _ rfl rfl hs)
  · exact .inr (lost _ hs)

/-! ## Two addresses -/

/-- The same variable twice: the distance of the values is that of their spans. -/
theorem span_dist {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {i : Nat} {c d : UInt64} {l h l' h' : Nat} (hs : σ.span (.v i c) = some (l, h))
    (hs' : σ.span (.v i d) = some (l', h')) : ((Vl.v i c).ev ρ).toNat + l' = ((Vl.v i d).ev ρ).toNat + l := by
  have key : ∀ (bs : List Bnd), (∀ b ∈ bs, BndIs ρ b) → findBnd i c bs = some (l, h) → findBnd i d bs = some (l', h') →
      ((Vl.v i c).ev ρ).toNat + l' = ((Vl.v i d).ev ρ).toNat + l := by
    intro bs
    induction bs with
    | nil => intro _ h; cases h
    | cons b bs ih =>
      intro hB h1 h2
      unfold findBnd at h1 h2
      split at h1
      · rename_i j c' hj
        simp only [hj] at h2
        split at h1
        · rename_i e; subst e
          simp only [↓reduceIte] at h2
          have hb := hB b List.mem_cons_self
          have g1 := hb.lo; have g2 := hb.hi
          rw [hj, UInt64.le_iff_toNat_le] at g1 g2
          have r1 := (shiftBnd_sound h1 g1 g2).2.2
          have r2 := (shiftBnd_sound h2 g1 g2).2.2
          have e : ∀ z, (Vl.v i c').ev ρ + (z - c') = (Vl.v i z).ev ρ := by
            intro z; simp only [Vl.ev]; rw [UInt64.add_assoc, UInt64.add_comm c', UInt64.sub_add_cancel]
          rw [e] at r1 r2
          omega
        · rename_i e
          rw [ite_eq_right e] at h2
          exact ih (fun b hb => hB b (List.mem_cons_of_mem _ hb)) h1 h2
      · rename_i c' hk
        simp only [hk] at h2
        exact ih (fun b hb => hB b (List.mem_cons_of_mem _ hb)) h1 h2
  exact key σ.bnds hb hs hs'

theorem apart_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a b : Vl} {la lb : Nat} (h : σ.apart a la b lb = true) :
    (a.ev ρ).toNat + la ≤ (b.ev ρ).toNat ∨ (b.ev ρ).toNat + lb ≤ (a.ev ρ).toNat := by
  unfold KSt.apart at h
  split at h
  · rename_i l h1 l' h2 hs hs'
    have g := span_sound hb hs; have g' := span_sound hb hs'
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rename_i i c j d
        rw [decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        have := span_dist hb hs hs'
        omega
      · cases h
  · cases h

theorem fresh_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {la : Nat} (h : σ.fresh a la = true) :
    ∀ i, i < la → ¬ InStale σ.stale ((a.ev ρ).toNat + i) := by
  intro i hi ⟨s, hs, h1, h2⟩
  unfold KSt.fresh at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.isEmpty_iff] at h; rw [h] at hs; cases hs
  · split at h
    · rename_i l h' hs'
      have g := span_sound hb hs'
      rw [List.all_eq_true] at h
      have := h s hs
      rw [decide_eq_true_eq] at this
      omega
    · cases h

/-! ## Stores -/

theorem in_cut {l h : Nat} {z : List (Nat × Nat)} {a : Nat} (H : InStale (cutRange l h z) a) : InStale z a ∧ (a < l ∨ h ≤ a) := by
  obtain ⟨s, hs, h1, h2⟩ := H
  unfold cutRange at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨t, ht, hs⟩ := hs
  have hs := (List.mem_filter.mp hs).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · dsimp only at h1 h2; exact ⟨⟨t, ht, by omega, by omega⟩, .inl (by omega)⟩
  · dsimp only at h1 h2; exact ⟨⟨t, ht, by omega, by omega⟩, .inr (by omega)⟩

theorem cut_in {l h : Nat} {z : List (Nat × Nat)} {a : Nat} (H : InStale z a) (ha : a < l ∨ h ≤ a) : InStale (cutRange l h z) a := by
  obtain ⟨s, hs, h1, h2⟩ := H
  unfold cutRange
  rcases ha with ha | ha
  · refine ⟨(s.1, min s.2 l), List.mem_flatMap.mpr ⟨s, hs, List.mem_filter.mpr ⟨by simp, by simp; omega⟩⟩, h1, by dsimp only; omega⟩
  · refine ⟨(max s.1 h, s.2), List.mem_flatMap.mpr ⟨s, hs, List.mem_filter.mpr ⟨by simp, by simp; omega⟩⟩, by dsimp only; omega, h2⟩

/-- A store leaves what is zero elsewhere. -/
theorem zero_after {m m' : GuestMem} {w : MemWidth} {b v : UInt64} (hs : m.store w b v = some m') {a : Nat} (hz : ZeroAt m a) (ha : a < b.toNat ∨ b.toNat + w.bytes.toNat ≤ a) :
    ZeroAt m' a := by
  have h0 : MemRel (fun x => b.toNat ≤ x ∧ x < b.toNat + w.bytes.toNat) m' m := (MemRel.refl _ m).store_left hs (fun i hi => ⟨by omega, by omega⟩)
  intro ix i hi he
  rw [h0.byte ix i hi (by rw [he]; omega)]
  have e := h0.lay.reg ix
  exact hz ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)

theorem first_after {L : Lims} {m m' : GuestMem} {w : MemWidth} {b v : UInt64} (hs : m.store w b v = some m') {a : Nat} (hz : FirstAt L m a) (ha : a < b.toNat ∨ b.toNat + w.bytes.toNat ≤ a) :
    FirstAt L m' a := by
  have h0 : MemRel (fun x => b.toNat ≤ x ∧ x < b.toNat + w.bytes.toNat) m' m := (MemRel.refl _ m).store_left hs (fun i hi => ⟨by omega, by omega⟩)
  intro ix i hi he
  rw [h0.byte ix i hi (by rw [he]; omega)]
  have e := h0.lay.reg ix
  exact hz ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)

theorem cutZero_sound {L : Lims} {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {m m' : GuestMem} {w : MemWidth} {a : Vl} {v : UInt64} (hz : ∀ x, InStale σ.zero x → FirstAt L m x)
    (hs : m.store w (a.ev ρ) v = some m') : ∀ x, InStale (σ.cutZero w a) x → FirstAt L m' x := by
  intro x hx
  unfold KSt.cutZero at hx
  split at hx
  · rename_i l h hsp
    obtain ⟨h1, h2⟩ := in_cut hx
    have := span_sound hb hsp
    exact first_after hs (hz x h1) (by omega)
  · obtain ⟨s, hs, _⟩ := hx; cases hs

theorem writable_own {L : Lims} {m : GuestMem} (hW : World L m) {c v : UInt64} {w : MemWidth} (h : L.own c.toNat w.bytes.toNat = true) :
    ∃ m', m.store w c v = some m' := by
  have hs : m.stack.vaddr.toNat = 0x200000000 := by rw [hW.stack.1]; rfl
  have hh : m.heap.vaddr.toNat = 0x300000000 := by rw [hW.heap.1]; rfl
  have hin : ∀ r : MemRegion, r.vaddr.toNat ≤ c.toNat → c.toNat + w.bytes.toNat ≤ r.vaddr.toNat + r.data.size →
      r.offsetOf c w.bytes = some (c.toNat - r.vaddr.toNat) := by
    intro r h1 h2
    unfold MemRegion.offsetOf
    have hge : c ≥ r.vaddr := by rw [ge_iff_le, UInt64.le_iff_toNat_le]; exact h1
    rw [ite_eq_left hge]
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hge, ite_eq_left (by omega)]
  rw [← Option.isSome_iff_exists]
  unfold Lims.own at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have := hW.stack.2.1
    unfold GuestMem.store
    dsimp only
    rw [hin m.stack (by omega) (by omega)]
    dsimp only
    rw [ite_eq_left hW.stack.2.2]
    rfl
  · have := hW.heap.2.1
    have eh : regionAt m (.flat .heap) = m.heap := rfl
    have hw : 0 < w.bytes.toNat := by cases w <;> decide
    -- nothing before the heap takes the address
    have none_of : ∀ rid o, rid ≠ MemRegionId.heap → (getRegion m rid).offsetOf c w.bytes = some o → False := by
      intro rid o e ho
      obtain ⟨g1, g2⟩ := offsetOf_spec ho
      refine hW.apart (.flat rid) (.flat .heap) o (c.toNat - 0x300000000) (fun x => e (by cases x; rfl)) ?_ ?_ ?_
      · show o < (getRegion m rid).data.size; omega
      · rw [eh]; omega
      · rw [eh, hh]; show (getRegion m rid).vaddr.toNat + o = _; omega
    unfold GuestMem.store
    dsimp only
    cases e1 : m.stack.offsetOf c w.bytes with
    | some o => exact (none_of .stack o (by decide) e1).elim
    | none =>
      cases e2 : m.input.offsetOf c w.bytes with
      | some o => exact (none_of .input o (by decide) e2).elim
      | none =>
        dsimp only
        rw [hin m.heap (by omega) (by omega)]
        dsimp only
        rw [ite_eq_left hW.heap.2.2]
        rfl

/-- A word of zero bytes in the stack or the heap. -/
theorem load_blank {L : Lims} {m : GuestMem} (hW : World L m) {c : UInt64} {w : MemWidth} (ho : L.own c.toNat w.bytes.toNat = true)
    (hz : ∀ i, i < w.bytes.toNat → ZeroAt m (c.toNat + i)) : m.load w c = some 0 := by
  obtain ⟨m', hs⟩ := writable_own (v := 0) hW ho
  obtain ⟨ix, o, hp, -⟩ := store_place hs
  obtain ⟨h1, h2, -⟩ := place_spec hp
  rw [load_place, hp]
  simp only [Option.map_some, Option.some.injEq]
  rw [readRegion_data]
  have key : readRegionBytes ⟨0, (regionAt m ix).data, false⟩ w o = readInput (regionAt m ix).data w o := by cases w <;> rfl
  rw [key]
  apply Sym.u64_ext
  intro k hk
  rw [Sym.readInput_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · rw [hz (k / 8) (by omega) ix (o + k / 8) (by omega) (by omega)]
    simp
  · simp [hb]

/-- A word of the facts, as long as nothing was written there. -/
theorem load_given {L : Lims} {m : GuestMem} (hW : World L m) {c : UInt64} {w : MemWidth} (hg : L.given c.toNat w.bytes.toNat = true)
    (hz : ∀ i, i < w.bytes.toNat → FirstAt L m (c.toNat + i)) : m.load w c = some (L.word c.toNat w) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hW.given w c hg)
  have hy' := hy
  rw [load_place, Option.map_eq_some_iff] at hy'
  obtain ⟨⟨ix, o⟩, hp, -⟩ := hy'
  obtain ⟨h1, h2, -⟩ := place_spec hp
  rw [load_place, hp]
  simp only [Option.map_some, Option.some.injEq]
  rw [readRegion_data]
  have key : ∀ (d : ByteArray) (o : Nat), readRegionBytes ⟨0, d, false⟩ w o = readInput d w o := by intro d o; cases w <;> rfl
  unfold Lims.word
  rw [key, key]
  apply Sym.u64_ext
  intro k hk
  rw [Sym.readInput_bit, Sym.readInput_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · have hj : k / 8 < w.bytes.toNat := by omega
    rw [hz (k / 8) hj ix (o + k / 8) (by omega) (by omega)]
    have : (ByteArray.mk ((List.range w.bytes.toNat).map fun i => L.byte (c.toNat + i)).toArray).get! (0 + k / 8) = L.byte (c.toNat + k / 8) := by
      show ((List.range w.bytes.toNat).map fun i => L.byte (c.toNat + i)).toArray[0 + k / 8]! = _
      rw [getElem!_pos _ _ (by simpa using hj)]; simp
    rw [this]
  · simp [hb]

theorem first_sound {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {a : Vl} {w : MemWidth} {z : UInt64} (h : σ.first L a w = some z) :
    p.mem.load w (a.ev ρ) = some z := by
  unfold KSt.first at h
  split at h
  · rename_i c
    split at h
    · rename_i hc
      rw [List.any_eq_true] at hc
      obtain ⟨s, hs, hc⟩ := hc
      rw [decide_eq_true_eq] at hc
      have hz : ∀ i, i < w.bytes.toNat → FirstAt L p.mem (c.toNat + i) := fun i hi => hr.zero _ ⟨s, hs, by omega, by omega⟩
      show p.mem.load w c = some z
      split at h
      · rename_i ho
        cases h
        refine load_blank hr.world ho fun i hi => (hz i hi).zero ?_
        unfold Lims.own at ho; unfold OwnAddr
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
        omega
      · split at h
        · rename_i hg; cases h; exact load_given hr.world hg hz
        · cases h
    · cases h
  · cases h

theorem Lims.own_sub {L : Lims} {l n c k : Nat} (h : L.own l n = true) (h1 : l ≤ c) (h2 : c + k ≤ l + n) : L.own c k = true := by
  unfold Lims.own at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-! ## Loads -/

theorem find_sound {σ : KSt} {ρ : Vals} {m : GuestMem} (hc : ∀ c ∈ σ.cells, CellIs ρ m c) {a x : Vl} {w : MemWidth} (h : σ.find a w = some x) :
    x.ok ρ.size = true ∧ m.load w (a.ev ρ) = some (x.ev ρ) := by
  unfold KSt.find at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, hf, rfl⟩ := h
  have h1 := List.find?_some hf
  rw [decide_eq_true_eq] at h1
  have := hc c (List.mem_of_find?_eq_some hf)
  exact ⟨this.x, by rw [← h1.1, ← h1.2]; exact this.eq⟩

theorem Vl.behind_ev {a b : Vl} {d : UInt64} (h : a.behind b = some d) (ρ : Vals) : a.ev ρ = b.ev ρ + d := by
  unfold Vl.behind at h
  split at h
  · cases h
    simp only [Vl.ev]
    rw [UInt64.add_comm, UInt64.sub_add_cancel]
  · split at h
    · rename_i e; subst e; cases h
      simp only [Vl.ev]
      rw [UInt64.add_assoc]
      congr 1
      rw [UInt64.add_comm, UInt64.sub_add_cancel]
    · cases h
  · cases h

theorem around_sound {σ : KSt} {ρ : Vals} {m : GuestMem} (hc : ∀ c ∈ σ.cells, CellIs ρ m c) (hA : Apart m) (hF : Fits m) {a x : Vl} {w : MemWidth} {n i : Nat}
    (h : σ.around a w = some (x, n, i)) :
    x.ok ρ.size = true ∧ m.load w (a.ev ρ) = some ((x.ev ρ >>> (8 * i).toUInt64) &&& top w) ∧ i + w.bytes.toNat ≤ n ∧ n ≤ 8 ∧ (x.ev ρ).toNat < 2 ^ (8 * n) := by
  unfold KSt.around at h
  obtain ⟨c, hm, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i d hd
    split at h
    · rename_i hle
      cases h
      have C := hc c hm
      refine ⟨C.x, ?_, hle, width_le _, ?_⟩
      · rw [Vl.behind_ev hd]; exact load_part hA hF C.eq hle
      · have := load_le C.eq
        rw [UInt64.le_iff_toNat_le, top_toNat] at this
        have : 0 < 2 ^ (8 * c.w.bytes.toNat) := Nat.two_pow_pos _
        omega
    · cases h
  · cases h

theorem eat_sound {ver : Version} {σ τ : KSt} {o : GOp} {t t' : GTree} {y : Vl} {ρ : Vals} {m : GuestMem} {z : UInt64} (h : σ.eat o t = some (y, τ, t')) (hn : ρ.size = σ.n)
    (ho : gop ver ρ m o = some (ρ.push z, m)) :
    gtree ver t ρ m = gtree ver t' (ρ.push z) m ∧ τ = { σ with n := σ.n + 1 } ∧ y.ok (ρ.push z).size = true ∧ y.ev (ρ.push z) = z := by
  unfold KSt.eat at h
  split at h
  · split at h
    · rename_i e; subst e
      cases h
      refine ⟨by simp only [gtree, ho, Option.bind_some], rfl, by simp [Vl.ok, hn], ?_⟩
      rw [← hn]; exact Vl.ev_new ρ z
    · cases h
  · cases h

theorem maskOp_sound (ver : Version) (ρ : Vals) (m : GuestMem) (x : Vl) (w : MemWidth) :
    gop ver ρ m (maskOp x w) = some (ρ.push (x.ev ρ &&& top w), m) := by
  unfold maskOp
  split
  · rename_i e; subst e
    simp only [gop, aluV, ↓reduceIte, evalAlu32, Bool.not_true, Bool.false_and, Bool.false_eq_true, Option.map_some]
    congr 3
    apply Sym.u64_ext
    intro k hk
    rw [and_top_bit _ _ _, Sym.u32_to64_bit]
    show (decide (k < 32) && ((x.ev ρ).toBitVec.setWidth 32).getLsbD k) = _
    rw [BitVec.getLsbD_setWidth]
    have : (MemWidth.b4.bytes).toNat = 4 := rfl
    by_cases h : k < 32 <;> simp [h, this]
  · simp [gop, aluV, evalAlu64, Vl.ev]

theorem shr_small {x : UInt64} {i n : Nat} {w : MemWidth} (hn : n ≤ 8) (h : i + w.bytes.toNat = n) (hx : x.toNat < 2 ^ (8 * n)) : (x >>> (8 * i).toUInt64) &&& top w = x >>> (8 * i).toUInt64 := by
  have hw := width_pos w
  apply and_top_of_le
  rw [UInt64.le_iff_toNat_le, top_toNat, UInt64.toNat_shiftRight]
  have hs : ((8 * i).toUInt64).toNat = 8 * i := by
    show (UInt64.ofNat _).toNat = _
    exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  rw [hs, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have : x.toNat / 2 ^ (8 * i) < 2 ^ (8 * w.bytes.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    rwa [show 8 * w.bytes.toNat + 8 * i = 8 * n by omega]
  omega

theorem grows_push2 {ρ : Vals} {y z : UInt64} : Grows ρ ((ρ.push y).push z) := fun x h => by
  obtain ⟨h1, h2⟩ := Grows.push ρ y x h
  obtain ⟨h3, h4⟩ := Grows.push (ρ.push y) z x h1
  exact ⟨h3, h4.trans h2⟩

theorem Grows.trans {ρ ρ' ρ'' : Vals} (h : Grows ρ ρ') (g : Grows ρ' ρ'') : Grows ρ ρ'' := fun x hx => by
  obtain ⟨h1, h2⟩ := h x hx
  obtain ⟨h3, h4⟩ := g x h1
  exact ⟨h3, h4.trans h2⟩

/-- Part of a known word: what the graph's shift and mask give is what the program loads. -/
theorem stepPart_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {d : Reg} {x : Vl} {n i : Nat} {t t' : GTree} {ρ : Vals} {m : GuestMem}
    (hd : d.toNat < 10) (hs : stepPart σ w d x n i t = some (σ', t')) (hn : ρ.size = σ.n) :
    ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p, x.ok ρ.size = true → i + w.bytes.toNat ≤ n → n ≤ 8 → (x.ev ρ).toNat < 2 ^ (8 * n) → KRel L σ ρ m p →
        KRel L σ' ρ' m (p.setReg d ((x.ev ρ >>> (8 * i).toUInt64) &&& top w)) := by
  unfold stepPart at hs
  split at hs
  · rename_i c
    cases hs
    exact ⟨ρ, rfl, hn, rfl, .refl ρ, fun p _ _ _ _ hr => hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨rfl, rfl⟩)⟩
  · rename_i j c
    rw [Option.bind_eq_some_iff] at hs
    obtain ⟨⟨y, τ, t₁⟩, h1, hs⟩ := hs
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨⟨z, τ', t₂⟩, h2, hs⟩ := hs
    cases hs
    -- the shift
    have A : ∃ ρ₁, gtree ver t ρ m = gtree ver t₁ ρ₁ m ∧ ρ₁.size = τ.n ∧ τ.units = σ.units ∧ Grows ρ ρ₁ ∧
        ((Vl.v j c).ok ρ.size = true → i < 8 → y.ok ρ₁.size = true ∧ y.ev ρ₁ = (Vl.v j c).ev ρ >>> (8 * i).toUInt64) ∧ ∀ p, KRel L σ ρ m p → KRel L τ ρ₁ m p := by
      split at h1
      · rename_i hi; subst hi; cases h1
        exact ⟨ρ, rfl, hn, rfl, .refl ρ, fun h _ => ⟨h, by simp⟩, fun p h => h⟩
      · obtain ⟨e1, rfl, e3, e4⟩ := eat_sound (ver := ver) (m := m) (z := (Vl.v j c).ev ρ >>> ((8 * i).toUInt64 &&& 63)) h1 hn (by simp [gop, aluV, evalAlu64, Vl.ev])
        refine ⟨_, e1, by simp [hn], rfl, .push ρ _, fun _ hi => ⟨e3, e4.trans ?_⟩, fun p h => h.push _⟩
        congr 1
        apply UInt64.toNat_inj.mp
        have hs : ((8 * i).toUInt64).toNat = 8 * i := by
          show (UInt64.ofNat _).toNat = _
          exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
        rw [UInt64.toNat_and, hs, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
    obtain ⟨ρ₁, a1, a2, a3, a4, a5, a6⟩ := A
    dsimp only at h2 ⊢
    split at h2
    · rename_i hw; cases h2
      refine ⟨ρ₁, a1, by rw [(bound_same _ _ _ _).1]; exact a2, by rw [(bound_same _ _ _ _).2]; exact a3, a4, fun p hx _ h8 hlt hr => ?_⟩
      have hp := width_pos w
      obtain ⟨b1, b2⟩ := a5 hx (by omega)
      rw [shr_small h8 hw hlt, ← b2]
      exact ((a6 p hr).setReg (by omega) (fun w hw => by cases hw; exact ⟨b1, rfl⟩)).bound b1 (by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _)
        (by rw [b2, ← shr_small h8 hw hlt]; exact and_top_le _ _)
    · obtain ⟨e1, rfl, e3, e4⟩ := eat_sound (ver := ver) (m := m) h2 a2 (maskOp_sound ver ρ₁ m y w)
      refine ⟨_, a1.trans e1, by rw [(bound_same _ _ _ _).1]; simp [KSt.set, a2], by rw [(bound_same _ _ _ _).2]; exact a3, a4.trans (.push _ _), fun p hx hle h8 hlt hr => ?_⟩
      have hp := width_pos w
      obtain ⟨b1, b2⟩ := a5 hx (by omega)
      rw [← b2]
      exact (((a6 p hr).push _).setReg (by omega) (fun w hw => by cases hw; exact ⟨e3, e4.symm⟩)).bound e3 (by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _)
        (by rw [e4]; exact and_top_le _ _)

/-- A load: the graph goes on with the same word, or both fail. -/
theorem stepLoad_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {d : Reg} {a : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem}
    (hd : d.toNat < 10) (hs : stepLoad L σ w d a t = some (σ', t')) (hn : ρ.size = σ.n) :
    (gtree ver t ρ m = none ∧ ∀ p x, Is ρ a x → KRel L σ ρ m p → p.mem.load w x = none) ∨
    ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x, Is ρ a x → KRel L σ ρ m p → ∃ y, p.mem.load w x = some y ∧ KRel L σ' ρ' m (p.setReg d y) := by
  unfold stepLoad at hs
  split at hs
  · cases hs
  rename_i a
  split at hs
  · rename_i v hf
    cases hs
    refine .inr ⟨ρ, rfl, hn, rfl, .refl ρ, fun p x ha hr => ?_⟩
    obtain ⟨h1, h2⟩ := find_sound hr.cells hf
    rw [(ha a rfl).2]
    exact ⟨_, h2, hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨h1, rfl⟩)⟩
  · split at hs
    · rename_i z hbl
      cases hs
      refine .inr ⟨ρ, rfl, hn, rfl, .refl ρ, fun p x ha hr => ?_⟩
      rw [(ha a rfl).2]
      exact ⟨z, first_sound hr hbl, hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨rfl, rfl⟩)⟩
    dsimp only at hs
    have part : (match σ.around a w with
        | some (x, n, i) => match stepPart σ w d x n i t with | some q => some q | none => some (σ.set d none, t)
        | none => match σ.span a with
          | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (σ.set d none, t) else none
          | none => none) = some (σ', t') →
        ∃ ρ', gtree ver t ρ m = gtree ver t' ρ' m ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
          ∀ p x, Is ρ (some a) x → KRel L σ ρ m p → ∃ y, p.mem.load w x = some y ∧ KRel L σ' ρ' m (p.setReg d y) := by
      intro hs
      split at hs
      · rename_i x n i har
        split at hs
        · rename_i q hq
          cases hs
          obtain ⟨ρ', g1, g2, g3, g4, g5⟩ := stepPart_sound (L := L) (ver := ver) (m := m) hd hq hn
          refine ⟨ρ', g1, g2, g3, g4, fun p y ha hr => ?_⟩
          obtain ⟨k1, k2, k3, k4, k5⟩ := around_sound hr.cells hr.world.apart hr.world.fits har
          exact ⟨_, by rw [(ha a rfl).2]; exact k2, g5 p k1 k3 k4 k5 hr⟩
        · cases hs
          refine ⟨ρ, rfl, hn, rfl, .refl ρ, fun p y ha hr => ?_⟩
          obtain ⟨k1, k2, k3, k4, k5⟩ := around_sound hr.cells hr.world.apart hr.world.fits har
          exact ⟨_, by rw [(ha a rfl).2]; exact k2, hr.setReg (by omega) (fun _ h => nomatch h)⟩
      · -- a word of the program's own that nobody knows
        split at hs
        · rename_i l h hsp
          split at hs
          · rename_i ho
            cases hs
            refine ⟨ρ, rfl, hn, rfl, .refl ρ, fun p y ha hr => ?_⟩
            obtain ⟨g1, g2⟩ := span_sound hr.bnds hsp
            have hw := width_pos w
            obtain ⟨m', hm⟩ := writable_own (v := 0) (w := w) hr.world (Lims.own_sub ho g1 (by omega))
            obtain ⟨ix, o, hp, -⟩ := store_place hm
            exact ⟨_, by rw [(ha a rfl).2, load_place, hp]; rfl, hr.setReg (by omega) (fun _ h => nomatch h)⟩
          · cases hs
        · cases hs
    split at hs
    · rename_i w' a' t''
      split at hs
      · rename_i hc
        obtain ⟨rfl, rfl, hfr⟩ := hc
        cases hs
        simp only [gtree, gop]
        cases hz : m.load w (a.ev ρ) with
        | none => exact .inl ⟨rfl, fun p x ha hr => by rw [(ha a rfl).2, hr.mem.load w _ (fresh_sound hr.bnds hfr), hz]⟩
        | some z =>
        refine .inr ⟨ρ.push z, rfl, by rw [(bound_same _ _ _ _).1]; simp [KSt.def, hn], by rw [(bound_same _ _ _ _).2]; rfl, .push ρ z, fun p x ha hr => ?_⟩
        obtain ⟨h1, h2⟩ := ha a rfl
        have hl : p.mem.load w x = some z := by rw [h2, hr.mem.load w _ (fresh_sound hr.bnds hfr)]; exact hz
        have hk := hr.defReg (d := d) (by omega) z
        have hnew : (Vl.v σ.n 0).ev (ρ.push z) = z := by rw [← hn]; exact Vl.ev_new ρ z
        have hk : KRel L { σ.def d with cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells } (ρ.push z) m (p.setReg d z) := { hk with cells := fun c hc => ?_ }
        · exact ⟨z, hl, hk.bound (by simp [Vl.ok, hn]) (by rw [UInt64.le_iff_toNat_le]; exact Nat.zero_le _) (by rw [hnew]; exact load_le hz)⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨Vl.ok_mono h1 (by simp), by simp [Vl.ok, hn], ?_⟩
          show p.mem.load w (a.ev (ρ.push z)) = some ((Vl.v σ.n 0).ev (ρ.push z))
          rw [Vl.ev_push h1, ← h2, hl, hnew]
        · exact (hr.cells c hc).push z
      · exact .inr (part hs)
    · exact .inr (part hs)

/-! ## Stores into both -/

theorem put_cells {L : Lims} {σ : KSt} {w : MemWidth} {a : Vl} {x : Option Vl} {ρ : Vals} {m : GuestMem} {p : VmState} {q : GuestMem} {y z : UInt64}
    (ha : Is ρ (some a) y) (hx : Is ρ x z) (hr : KRel L σ ρ m p) (hq : p.mem.store w y z = some q) : ∀ c ∈ (σ.put w a x).cells, CellIs ρ q c := by
  intro c hc
  obtain ⟨a1, a2⟩ := ha a rfl
  simp only [KSt.put, List.mem_append] at hc
  rcases hc with hc | hc
  · cases x with
    | none => cases hc
    | some x =>
    obtain ⟨x1, x2⟩ := hx x rfl
    dsimp only at hc
    unfold KSt.stored at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc
      refine ⟨a1, x1, ?_⟩
      show q.load .b8 (a.ev ρ) = _
      rw [← a2, load_after_self hq, x2, and_top_of_le (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _))]
    · simp only [List.mem_singleton] at hc; subst hc
      exact ⟨a1, rfl, by show q.load w (a.ev ρ) = _; rw [← a2, load_after_self hq, x2]; rfl⟩
    · split at hc
      · rename_i l h hs
        split at hc
        · rename_i hle
          simp only [List.mem_singleton] at hc; subst hc
          have := (span_sound hr.bnds hs).2
          exact ⟨a1, x1, by show q.load w (a.ev ρ) = _; rw [← a2, load_after_self hq, x2, and_top_of_le (by rw [UInt64.le_iff_toNat_le]; omega)]⟩
        · cases hc
      · cases hc
  · simp only [KSt.kill, List.mem_filter] at hc
    obtain ⟨hm, hap⟩ := hc
    have hC := hr.cells c hm
    refine ⟨hC.a, hC.x, ?_⟩
    rw [load_after_apart hq, hC.eq]
    have := apart_sound hr.bnds hap
    rw [← a2] at this
    exact this

/-- What happened to the graph's memory: nothing, or what the store at the head of the tree does. -/
def Stored (t : GTree) (ρ : Vals) (m m' : GuestMem) : Prop := m' = m ∨ ∃ w a x k, t = .op (.store w a x) k ∧ m.store w (a.ev ρ) (x.ev ρ) = some m'

/-- A store of the program: the graph stores the same, or leaves it out, or both fail. -/
def StoreStep (L : Lims) (ver : Version) (σ σ' : KSt) (w : MemWidth) (a : Vl) (x : Option Vl) (t t' : GTree) (ρ : Vals) (m : GuestMem) : Prop :=
  (gtree ver t ρ m = none ∧ ∀ p y z, Is ρ (some a) y → Is ρ x z → KRel L σ ρ m p → p.mem.store w y z = none) ∨
  ∃ m', gtree ver t ρ m = gtree ver t' ρ m' ∧ σ'.n = σ.n ∧ σ'.units = σ.units ∧ Stored t ρ m m' ∧
    ∀ p y z, Is ρ (some a) y → Is ρ x z → KRel L σ ρ m p → ∃ q, p.mem.store w y z = some q ∧ KRel L σ' ρ m' { p with mem := q }

theorem Lims.own_addr {L : Lims} {l n x : Nat} (h : L.own l n = true) (h1 : l ≤ x) (h2 : x < l + n) : OwnAddr L x := by
  unfold Lims.own at h
  unfold OwnAddr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem spill_in {z : List (Nat × Nat)} {l h x : Nat} : InStale (spillIn z l h) x → InStale z x ∨ (l ≤ x ∧ x < h) := by
  unfold spillIn
  split
  · exact .inl
  · rintro ⟨s, h1, h2⟩
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact .inr h2
    · exact .inl ⟨s, h1, h2⟩

theorem spill_sub {z : List (Nat × Nat)} {l h x : Nat} (H : InStale z x ∨ (l ≤ x ∧ x < h)) : InStale (spillIn z l h) x := by
  unfold spillIn
  split
  · rename_i hc
    rcases H with H | H
    · exact H
    · rw [List.any_eq_true] at hc
      obtain ⟨s, hs, hc⟩ := hc
      rw [decide_eq_true_eq] at hc
      exact ⟨s, hs, by omega, by omega⟩
  · rcases H with ⟨s, h1, h2⟩ | H
    · exact ⟨s, List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨_, List.mem_cons_self, H⟩

/-- The program stores in its own stack or heap, the graph does not. -/
theorem KRel.spill {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {w : MemWidth} {a : Vl} {l h : Nat} (hs : σ.span a = some (l, h))
    (ho : L.own l (h + w.bytes.toNat - l) = true) (v : UInt64) : ∃ q, p.mem.store w (a.ev ρ) v = some q ∧
      ∀ cells, (∀ c ∈ cells, CellIs ρ q c) → KRel L ({ σ with cells := cells, zero := σ.cutZero w a }.spill l (h + w.bytes.toNat)) ρ m { p with mem := q } := by
  obtain ⟨g1, g2⟩ := span_sound hr.bnds hs
  have hw := width_pos w
  obtain ⟨q, hq⟩ := writable_own (v := v) (w := w) hr.world (Lims.own_sub ho g1 (by omega))
  refine ⟨q, hq, fun cells hc => ?_⟩
  have hz : ∀ b, InStale (σ.cutZero w a) b → FirstAt L q b := cutZero_sound hr.bnds hr.zero hq
  exact { hr with
    cells := hc
    mem := (hr.mem.mono fun b hb => spill_sub (l := l) (h := h + w.bytes.toNat) (.inl hb)).store_left hq fun i hi => spill_sub (.inr ⟨by omega, by omega⟩)
    world := hr.world.same (store_lay hq)
    own := fun b hb => (spill_in hb).elim (hr.own b) fun H => Lims.own_addr ho H.1 (by omega)
    zero := hz }

theorem dropStore_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {a : Vl} {x : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem}
    (hs : dropStore L (σ.put w a x) w a t = some (σ', t')) : StoreStep L ver σ σ' w a x t t' ρ m := by
  unfold dropStore at hs
  split at hs
  · rename_i l h hsp
    split at hs
    · rename_i ho
      cases hs
      refine .inr ⟨m, rfl, rfl, rfl, .inl rfl, fun p y z ha hx hr => ?_⟩
      have a2 := (ha _ rfl).2
      obtain ⟨q, hq, hk⟩ := hr.spill (w := w) (show σ.span a = some (l, h) from hsp) ho z
      rw [← a2] at hq
      exact ⟨q, hq, hk _ (put_cells ha hx hr hq)⟩
    · cases hs
  · cases hs

theorem stepStore_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {a x : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem}
    (hs : stepStore L σ w a x t = some (σ', t')) : ∃ a', a = some a' ∧ StoreStep L ver σ σ' w a' x t t' ρ m := by
  unfold stepStore at hs
  split at hs
  · rename_i a
    refine ⟨a, rfl, ?_⟩
    split at hs
    · rename_i w' a' x' t''
      split at hs
      · rename_i hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        cases hs
        unfold StoreStep
        simp only [gtree, gop]
        cases hm : m.store w (a.ev ρ) (x'.ev ρ) with
        | none =>
          refine .inl ⟨rfl, fun p y z ha hx hr => ?_⟩
          rw [(ha a rfl).2, (hx x' rfl).2]
          have := store_isSome hr.mem.lay w (a.ev ρ) (x'.ev ρ) (x'.ev ρ)
          rw [hm] at this
          simpa using this
        | some m' =>
        refine .inr ⟨m', rfl, rfl, rfl, .inr ⟨w, a, x', _, rfl, hm⟩, fun p y z ha hx hr => ?_⟩
        have a2 := (ha a rfl).2; have x2 := (hx x' rfl).2
        rw [← a2, ← x2] at hm
        obtain ⟨q, hq, hM⟩ := hr.mem.store_both hr.world.apart hm
        have hz : ∀ b, InStale (σ.cutZero w a) b → FirstAt L q b := cutZero_sound hr.bnds hr.zero (v := z) (by rw [← a2]; exact hq)
        exact ⟨q, hq, { hr with cells := put_cells ha hx hr hq, mem := hM.mono fun _ h => h.1, world := hr.world.same (store_lay hq), zero := hz }⟩
      · exact dropStore_sound hs
    · exact dropStore_sound hs
  · cases hs

end Trjitt.Decompile.Kind
