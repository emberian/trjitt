-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64MacroTotal
import Trjitt.Backend.X64ColdSliceReplay

/-!
# The runs a chain hands to the cold stepper

`pooledRun` collects the operations the stepper runs as the guest does. The pool has a word for each of their slots (`run_over`), so it always takes such a run (`takes_run`), and going over the words is
going over the operations (`Whole`). Nothing about a run is left for the compiler to check.
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.ColdOp Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.X64ColdMacro (MacroAt WordsAt PairAt replaysAt insns_tail inTurn macroInsns)
open Trjitt.Backend.X64ColdSlice (RunOver Whole unit_cost)

variable {ir : PackedIrProg}

/-- A word spans at least one slot. -/
theorem decode_pos {pc stride : Nat} {t : Option Token} (h : decodeColdIrSlot ir pc false = .ok (stride, t)) : 0 < stride := by
  unfold decodeColdIrSlot at h
  dsimp only at h
  have pos := IrOpView.slotStride_pos (ir.getSlot pc)
  generalize hop : ir.getSlot pc = op at *
  (repeat' split at h) <;> first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨h, -⟩ := h; omega)

/-- A single instruction that goes on has one word, which spans the slots it does. -/
theorem unit_word (wf : TargetIrWf ir) {pc : Nat} (hpc : pc < ir.numSlots) (hu : unitSlot (ir.getSlot pc) = true) (hl : leavesBlock (ir.getSlot pc) = false) :
    ∃ tok, decodeColdIrSlot ir pc false = .ok ((ir.getSlot pc).slotStride, some tok) := by
  have hw := wf.operands pc hpc
  have hf := wf.fits pc hpc
  unfold decodeColdIrSlot
  rw [if_neg (Nat.not_le.mpr hpc)]
  have o16 : ∀ o : Int16, (Int16.ofInt o.toInt).toInt = o.toInt := fun o => by rw [Int16.ofInt_toInt]
  generalize ir.getSlot pc = op at *
  cases op with
  | alu64Imm aop => cases aop <;> exact ⟨_, rfl⟩
  | alu64Reg aop =>
    cases aop <;> first
      | exact ⟨_, rfl⟩
      | (exfalso; revert hw; simp [IrOpView.operandOk, alu64RegOpOk, alu32OpOk])
  | alu32Imm aop =>
    cases aop <;> first
      | exact ⟨_, rfl⟩
      | (exfalso; revert hw; simp [IrOpView.operandOk, alu64RegOpOk, alu32OpOk])
  | alu32Reg aop =>
    cases aop <;> first
      | exact ⟨_, rfl⟩
      | (exfalso; revert hw; simp [IrOpView.operandOk, alu64RegOpOk, alu32OpOk])
  | nop c =>
    have hc : c ≤ 1 := by
      by_cases h : c = 0
      · subst h; decide
      · have hf : decide ((if c == 0 then 1 else c.toNat) ≤ 1) = true := hf
        rw [if_neg (by simpa using h), decide_eq_true_eq] at hf
        exact UInt8.le_iff_toNat_le.mpr hf
    exact ⟨_, by dsimp only; rw [if_pos hc]⟩
  | fastWinLoad ws w d base off dl => exact ⟨_, by dsimp only; rw [if_pos (by simp [o16])]; rfl⟩
  | fastWinStoreReg ws w base src off dl => exact ⟨_, by dsimp only; rw [if_pos (by simp [o16])]; rfl⟩
  | fastWinStoreImm ws w base off dl imm => exact ⟨_, by dsimp only; rw [if_pos (by simp [o16])]; rfl⟩
  | macroOp => exact absurd (show false = true from hu) (by decide)
  | _ => first
      | exact ⟨_, rfl⟩
      | cases hl

/-- **What an operation of a run is**: one instruction with its word, or a macro that is its words. Behind it stand single instructions. -/
theorem pooled_op (wf : TargetIrWf ir) {pc : Nat} (hpc : pc < ir.numSlots) (hk : (ir.getSlot pc).isKey = false) (h : isPooled ir pc = true) :
    ((unitSlot (ir.getSlot pc) = true ∧ ∃ tok, decodeColdIrSlot ir pc false = .ok ((ir.getSlot pc).slotStride, some tok)) ∨ ∃ E, MacroAt ir pc E) ∧
      ∀ q, pc < q → q < pc + (ir.getSlot pc).slotStride → unitSlot (ir.getSlot q) = true := by
  simp only [isPooled, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hl, -⟩, hr⟩ := h
  have two : ∀ {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}, ir.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 → (k = .winLoadPair64 ∨ k = .winStorePair64) →
      (ir.getSlot pc).slotStride = 2 ∧ unitSlot (ir.getSlot (pc + 1)) = true := fun {k sp ct ca r0 r1 r2 r3 a0 a1} hs hk' => by
    have T := wf.tails pc hpc
    rw [hs] at T ⊢
    rcases hk' with rfl | rfl
    · obtain ⟨⟨rfl, -, -⟩, _, _, _, e, -⟩ := T; exact ⟨rfl, by rw [e]; rfl⟩
    · obtain ⟨⟨rfl, -, -⟩, _, _, _, e, -⟩ := T; exact ⟨rfl, by rw [e]; rfl⟩
  have pos : 0 < (ir.getSlot pc).slotStride := IrOpView.slotStride_pos _
  have seen : inTurn (ir.getSlot pc) = true ∨ ∃ i t, PairAt ir pc i t := by
    cases ht : inTurn (ir.getSlot pc) with
    | true => exact .inl rfl
    | false =>
      refine .inr ?_
      generalize hs : ir.getSlot pc = op at ht hk
      cases op with
      | macroOp k =>
        cases k <;> first
          | (cases ht; done)
          | (cases hk; done)
          | exact X64MacroTotal.pairAt_of_tails wf hpc hs (.inl rfl)
          | exact X64MacroTotal.pairAt_of_tails wf hpc hs (.inr rfl)
      | _ => cases ht
  constructor
  · cases hu : unitSlot (ir.getSlot pc) with
    | true => exact .inl ⟨rfl, unit_word wf hpc hu hl⟩
    | false =>
      right
      suffices ht : (X64ColdMacro.macroToks ir pc).isSome = true by
        obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp ht
        exact ⟨toks, X64ColdMacro.macro_sound wf.toPackedIrWf wf.operands hpc ht⟩
      unfold X64ColdMacro.macroToks
      rcases seen with ht | ⟨i, t, j, hp, e1, e2⟩
      · have hf : (X64ColdMacro.fixedToks ir pc).isSome = true := by
          unfold replaysAt at hr
          generalize hs : ir.getSlot pc = op at ht hr hu hl
          cases op with
          | macroOp k => cases k <;> first | exact hr | (cases ht; done)
          | fusedCmpBranch => cases hl
          | _ => cases hu
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf
        rw [hx]; rfl
      · have : (X64ColdMacro.pairToks ir pc).isSome = true ∨ (X64ColdMacro.storePairToks ir pc).isSome = true := by
          rcases hp with hp | hp
          · left; unfold X64ColdMacro.pairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
          · right; unfold X64ColdMacro.storePairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
        rcases this with h | h <;> simp [h]
  · intro q h1 h2
    generalize hs : ir.getSlot pc = op at *
    cases op with
    | lddw =>
      obtain rfl : q = pc + 1 := by simp only [IrOpView.slotStride] at h2; omega
      unfold replaysAt at hr; rw [hs] at hr; exact hr
    | macroOp k =>
      by_cases hp : k = .winLoadPair64 ∨ k = .winStorePair64
      · obtain ⟨a, b⟩ := two rfl hp
        obtain rfl : q = pc + 1 := by omega
        exact b
      · refine insns_tail ?_ h1 (by rw [hs]; exact h2)
        unfold replaysAt at hr
        rw [hs] at hr
        have hr : (X64ColdMacro.fixedToks ir pc).isSome = true := by
          cases k <;> first
            | exact hr
            | exact absurd (.inl rfl) hp
            | exact absurd (.inr rfl) hp
            | (cases hk; done)
        cases he : (macroInsns ir pc).isEmpty with
        | false => rfl
        | true => unfold X64ColdMacro.fixedToks at hr; rw [he] at hr; cases hr
    | fusedCmpBranch => cases hl
    | _ => simp only [IrOpView.slotStride] at h2; omega

/-! ## The words of a run -/

theorem words_run {last : Nat} : ∀ {E rest : List Token} {pc : Nat}, WordsAt ir pc E → pc + E.length ≤ last → RunOver ir last (pc + E.length) rest → RunOver ir last pc (E ++ rest)
  | [], _, _, _, _, h => h
  | e :: E, rest, pc, ⟨a, b, c⟩, hl, h => by
    rw [List.length_cons] at hl h
    exact .next a (by omega) b (words_run (E := E) c (by omega) (by rwa [show pc + 1 + E.length = pc + (E.length + 1) by omega]))

/-- **Every run has its words**, and they are its operations. -/
theorem run_over (wf : TargetIrWf ir) : ∀ (n : Nat) {a e : Nat}, e - a ≤ n → Strides ir a e → e ≤ ir.numSlots →
    (∀ q, Strides ir a q → q < e → isPooled ir q = true ∧ (ir.getSlot q).isKey = false) →
    (∃ toks, RunOver ir e a toks) ∧ ∀ q, a ≤ q → q < e → Whole ir e q
  | n, a, e, hn, st, he, ops => by
    cases st with
    | refl => exact ⟨⟨[], .stop⟩, fun q h1 h2 => by omega⟩
    | step st =>
      have pos : 0 < (ir.getSlot a).slotStride := IrOpView.slotStride_pos _
      have hle := st.le
      obtain ⟨o1, o2⟩ := ops a (.refl _) (by omega)
      obtain ⟨p, tail⟩ := pooled_op wf (by omega) o2 o1
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨⟨toks, r⟩, w⟩ := run_over wf n (a := a + (ir.getSlot a).slotStride) (by omega) st he (fun q h1 h2 => ops q (.step h1) h2)
      refine ⟨?_, fun q h1 h2 => ?_⟩
      · rcases p with ⟨-, tok, d⟩ | ⟨E, hM⟩
        · exact ⟨_, .next (by omega) (by omega) d r⟩
        · exact ⟨_, words_run hM.words (by rw [← hM.stride]; omega) (by rw [← hM.stride]; exact r)⟩
      · by_cases h : a + (ir.getSlot a).slotStride ≤ q
        · exact w q h h2
        by_cases hq : q = a
        · subst hq
          exact p.imp (fun h => h.1) fun ⟨E, hM⟩ => ⟨E, hM, by rw [← hM.stride]; omega⟩
        · exact .inl (tail q (by omega) (by omega))

/-- **The pool takes a run that has its words.** -/
theorem takes_run {last pc : Nat} {toks : List Token} (h : RunOver ir last pc toks) : ∀ (pool : ColdPool) (cnt n : Nat), last - pc < n → (ColdPool.appendRun.go ir last 0 pool pc cnt n).2 = true := by
  induction h with
  | stop =>
    intro pool cnt n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [ColdPool.appendRun.go]
    simp
  | @next pc stride tok rest lt hlt dec tail ih =>
    intro pool cnt n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs : 0 < stride := decode_pos dec
    obtain ⟨w, lit⟩ := tok
    rw [ColdPool.appendRun.go, if_neg (Nat.not_le.mpr hlt)]
    simp only [inline, dec, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ n (by omega)

/-! ## Collecting a run -/

/-- **Where a run ends**, on the way over the operations up to `stop`. -/
theorem pooledRun_spec {stop : Nat} : ∀ (fuel : Nat) {pc : Nat} (n : Nat), stop - pc ≤ fuel → Strides ir pc stop →
    Strides ir pc (pooledRun ir stop fuel pc n).1 ∧ Strides ir (pooledRun ir stop fuel pc n).1 stop ∧ (∀ q, Strides ir pc q → q < (pooledRun ir stop fuel pc n).1 → isPooled ir q = true) ∧
      (pooledRun ir stop fuel pc n).2 = n + blockCuSum ir pc (pooledRun ir stop fuel pc n).1 ∧ ((pooledRun ir stop fuel pc n).1 = pc → pc < stop → isPooled ir pc = false)
  | 0, pc, n, hn, st => by
    have := st.le
    show Strides ir pc pc ∧ Strides ir pc stop ∧ (∀ q, Strides ir pc q → q < pc → _) ∧ n = n + blockCuSum ir pc pc ∧ (pc = pc → pc < stop → _)
    exact ⟨.refl _, st, fun q h1 h2 => absurd h1.le (by omega), by rw [blockCuSum_of_ge ir (Nat.le_refl _)]; rfl, fun _ h => by omega⟩
  | fuel + 1, pc, n, hn, st => by
    have pos : 0 < (ir.getSlot pc).slotStride := IrOpView.slotStride_pos _
    rw [pooledRun]
    by_cases hc : (decide (pc < stop) && isPooled ir pc) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases st with
      | refl => omega
      | step st =>
        obtain ⟨h1, h2, h3, h4, -⟩ := pooledRun_spec fuel (n + (ir.getSlot pc).maxCu) (by omega) st
        have hle := h1.le
        refine ⟨.step h1, h2, fun q a b => ?_, ?_, fun h => by omega⟩
        · cases a with
          | refl => exact hc.2
          | step a => exact h3 q a b
        · rw [h4, blockCuSum_of_lt ir (cur := pc) (by omega)]; omega
    · rw [if_neg hc]
      refine ⟨.refl _, st, fun q h1 h2 => absurd h1.le (by dsimp only at h2; omega), by dsimp only; rw [blockCuSum_of_ge ir (Nat.le_refl _)]; rfl, fun _ h => ?_⟩
      cases hp : isPooled ir pc with
      | false => rfl
      | true => exact absurd (by rw [decide_eq_true h, hp]; rfl) hc

#trjitt_verify_axioms run_over
#trjitt_verify_axioms takes_run
#trjitt_verify_axioms pooledRun_spec

end Trjitt.Backend.Arm64Cold
