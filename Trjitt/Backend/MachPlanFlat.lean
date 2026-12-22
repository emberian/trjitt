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

/-- The slice is plain, or the one made for a comparison at its first slot. -/
def KeyOrPlain (ir : PackedIrProg) (sl : MachSlice) : Prop :=
  sl.kind = .plain ∨ ∃ id, pubkeySliceRaw? ir sl.startPc.toNat id (rawLoAt ir sl.startPc.toNat) = some sl.kind

theorem mem_push {α : Type} {P : α → Prop} {a : Array α} {x : α} (h : ∀ y ∈ a.toList, P y) (hx : P x) : ∀ y ∈ (a.push x).toList, P y := fun y hy => by
  rw [Array.toList_push] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]; exact hx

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
    · rw [n1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cps_eq, n2]
      dsimp only
      obtain ⟨j, n, hpk, hrun⟩ := buildPlainSliceLoop_spec ir endPc.toNat endPc (endPc.toNat - (cur + rawStrideOf (rawLoAt ir cur)))
        (cur + rawStrideOf (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
      rw [hpk, unpack_hi, unpack_lo]
      refine outer_flat ir endPc hn rem _ _ _ _ (fun hlt => ?_) (mem_push h (.inl rfl))
      by_cases hj : j < endPc.toNat
      · rw [sliceEnd_toNat_lt hj]
        have := hrun.strides
        rw [rawStrideOf_eq] at this
        exact (hc hcur).trans (.step this)
      · rw [sliceEnd_ge (by omega)] at hlt; exact absurd hlt (Nat.lt_irrefl _)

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
  exact key fun pc hs hlt => hn b hb pc (MachPlanSliceProofs.Strides.congr (ir := ir) (ir' := Reach.directView ir) (fun _ => rfl) hs) hlt

#trjitt_verify_axioms noAccess_of
#trjitt_verify_axioms flat_kinds

end Trjitt.Backend.MachPlanWindowProofs
