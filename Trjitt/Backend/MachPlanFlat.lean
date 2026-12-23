import Trjitt.Backend.MachPlanWindowCover

/-!
# Plans of programs without window operations

`flat_kinds`: when no operation of a program is a window access or a window check, the planner makes plain slices only, and the slice of two
window checks for a pubkey comparison.
-/

namespace Trjitt.Backend.MachPlanWindowProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.MachPlanSliceProofs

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

/-- The slice is plain, with no comparison behind its first slot and none the planner could take at it, or the one made for a comparison at its
    first slot. -/
def KeyOrPlain (ir : PackedIrProg) (sl : MachSlice) : Prop :=
  (sl.kind = .plain ∧ (∀ id, pubkeySliceRaw? ir sl.startPc.toNat id (rawLoAt ir sl.startPc.toNat) = none) ∧
    ∀ pc, Strides ir sl.startPc.toNat pc → sl.startPc.toNat < pc → pc < sl.endPc.toNat → NoKey ir pc) ∨ ∃ id, pubkeySliceRaw? ir sl.startPc.toNat id (rawLoAt ir sl.startPc.toNat) = some sl.kind

theorem mem_push {α : Type} {P : α → Prop} {a : Array α} {x : α} (h : ∀ y ∈ a.toList, P y) (hx : P x) : ∀ y ∈ (a.push x).toList, P y := fun y hy => by
  rw [Array.toList_push] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]; exact hx

/-- A plain slice ends in front of a comparison. -/
theorem plainLoop_keys (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) : ∀ (fuel jCur : Nat) (slCu : UInt32), ∃ j n,
    buildPlainSliceLoop ir ep endPc fuel jCur slCu = ((sliceEnd ep endPc j).toUInt64 <<< 32) ||| (slCu + n.toUInt32).toUInt64 ∧
    CuRun ir ep jCur j n ∧ ∀ pc, Strides ir jCur pc → pc < j → NoKey ir pc
  | 0, jCur, slCu => ⟨jCur, 0, by rw [u32_add_zero]; rfl, .refl _, fun pc h hlt => by have := h.le; omega⟩
  | fuel + 1, jCur, slCu => by
    have here : ∀ pc, Strides ir jCur pc → pc < jCur → NoKey ir pc := fun pc h hlt => by have := h.le; omega
    unfold buildPlainSliceLoop
    split
    · rename_i hj
      dsimp only
      split
      · refine ⟨jCur, 0, ?_, .refl _, here⟩
        simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]
      · rename_i hstop
        obtain ⟨j, n, heq, hrun, hk⟩ := plainLoop_keys ir ep endPc fuel (jCur + rawStrideOf (rawLoAt ir jCur))
          (slCu + (rawMaxCuOf (rawLoAt ir jCur)).toUInt32)
        refine ⟨j, (ir.getSlot jCur).maxCu + n, ?_, .step hj ?_, fun pc h hlt => ?_⟩
        · rw [heq, toUInt32_add, ← u32_add_assoc, rawMaxCuOf_eq]
        · rw [← rawStrideOf_eq]; exact hrun
        · cases h with
          | refl =>
            simp only [Bool.or_eq_true, not_or] at hstop
            unfold NoKey
            exact Bool.eq_false_iff.mpr hstop.1.2
          | step h => rw [← rawStrideOf_eq] at h; exact hk pc h hlt
    · rename_i hj
      refine ⟨jCur, 0, ?_, .refl _, here⟩
      simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]

theorem outer_flat (ir : PackedIrProg) (endPc : UInt32) {sp : Nat} (hn : ∀ pc, Strides ir sp pc → pc < endPc.toNat → NoAccess ir pc) :
    ∀ (rem cur : Nat) (cu : UInt32) (sls : Array MachSlice) (d : UInt32), (cur < endPc.toNat → Strides ir sp cur) →
      (∀ s ∈ sls.toList, KeyOrPlain ir s) → ∀ s ∈ (buildSlicesOuterLoop ir endPc.toNat endPc rem cur cu sls d).1.toList, KeyOrPlain ir s
  | 0, _, _, _, _, _, h => h
  | rem + 1, cur, cu, sls, d, hc, h => by
    unfold buildSlicesOuterLoop
    split
    rotate_left
    · exact h
    rename_i hcur
    obtain ⟨n1, n2⟩ := hn cur (hc hcur) hcur
    dsimp only
    split
    · rename_i kind hpk
      refine outer_flat ir endPc hn rem _ _ _ _ (fun _ => ?_) (mem_push h (.inr ⟨d, ?_⟩))
      · rw [rawStrideOf_eq]; exact (hc hcur).snoc
      · rw [show (_ : MachSlice).startPc.toNat = cur from toNat_toUInt32_of_lt hcur]; exact hpk
    · rename_i hpk0
      rw [n1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cps_eq, n2]
      dsimp only
      obtain ⟨j, n, hpk, hrun, hkey⟩ := plainLoop_keys ir endPc.toNat endPc (endPc.toNat - (cur + rawStrideOf (rawLoAt ir cur)))
        (cur + rawStrideOf (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
      rw [hpk, unpack_hi, unpack_lo]
      refine outer_flat ir endPc hn rem _ _ _ _ (fun hlt => ?_) (mem_push h (.inl ⟨rfl, ?_, ?_⟩))
      by_cases hj : j < endPc.toNat
      · rw [sliceEnd_toNat_lt hj]
        have := hrun.strides
        rw [rawStrideOf_eq] at this
        exact (hc hcur).trans (.step this)
      · rw [sliceEnd_ge (by omega)] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · intro id'
        rw [show (cur.toUInt32).toNat = cur from toNat_toUInt32_of_lt hcur]
        exact pubkeyRaw_none hpk0 id'
      · intro pc h1 h2 h3
        dsimp only at h1 h2 h3
        rw [show (cur.toUInt32).toNat = cur from toNat_toUInt32_of_lt hcur] at h1 h2
        cases h1 with
        | refl => omega
        | step h1 =>
          refine hkey pc (by rw [rawStrideOf_eq]; exact h1) ?_
          by_cases hj : j < endPc.toNat
          · rwa [sliceEnd_toNat_lt hj] at h3
          · rw [sliceEnd_ge (by omega)] at h3; omega

/-- **The slices of a program whose operations are no window accesses.** `hs`: blocks start at operations. -/
theorem flat_kinds (ir : PackedIrProg) (cfg : CfgSummary)
    (hn : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ pc, Strides ir b.startPc.toNat pc → pc < b.endPc.toNat → NoAccess ir pc) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ s ∈ b.slices.toList, KeyOrPlain ir s := by
  intro b hb
  have key : (∀ pc, Strides (Reach.directView ir) b.startPc.toNat pc → pc < b.endPc.toNat → NoAccess (Reach.directView ir) pc) →
      ∀ s ∈ b.slices.toList, KeyOrPlain (Reach.directView ir) s := by
    rw [buildMachPlan_blocks] at hb
    refine buildMachBlocksLoop_forall _ _ _ (fun b => (∀ pc, Strides _ b.startPc.toNat pc → pc < b.endPc.toNat → NoAccess _ pc) →
      ∀ s ∈ b.slices.toList, KeyOrPlain _ s) ?_ _ _ _ _ _ _ (fun b hb => by simp at hb) b hb
    intro i bid s e oocs faults d _ hn
    exact outer_flat _ e hn _ _ _ _ _ (fun _ => .refl _) (fun s hs => by simp at hs)
  intro s hs
  rcases key (fun pc hs hlt => hn b hb pc (MachPlanSliceProofs.Strides.congr (ir := ir) (ir' := Reach.directView ir) (fun _ => rfl) hs) hlt) s hs with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨h1, h2, fun pc h => h3 pc (MachPlanSliceProofs.Strides.congr (ir := Reach.directView ir) (ir' := ir) (fun _ => rfl) h)⟩
  · exact .inr h

#trjitt_verify_axioms noAccess_of
#trjitt_verify_axioms flat_kinds

end Trjitt.Backend.MachPlanWindowProofs
