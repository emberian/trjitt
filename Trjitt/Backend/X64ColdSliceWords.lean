import Trjitt.Backend.X64ColdBlockRun
import Trjitt.Backend.X64ColdTakes

/-!
# The words of a replayed slice

`run_of_success`: what the pool appends for a slice is one reference per slot, up to the slice's end exactly. `run_toks`: the
stepper knows every one of these words, for slots of one instruction and for macros that are their words.
-/

namespace Trjitt.Backend.X64ColdSlice
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract HostLayout)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (as_list l_mov32ri emitItems_append)
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdMacro

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The words of a slice -/

/-- The words the pool takes for the slots `[pc, last)`. -/
inductive RunOver (p : PackedIrProg) (last : Nat) : Nat → List Token → Prop
  | stop : RunOver p last last []
  | next {pc stride : Nat} {tok : Token} {rest : List Token} (lt : pc < p.numSlots) (hlt : pc < last)
      (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) (tail : RunOver p last (pc + stride) rest) :
      RunOver p last pc (tok :: rest)

/-- A run without a charge of its own ends exactly at the end of its range. -/
theorem run_of_success {p : PackedIrProg} {last : Nat} (n : Nat) (pool : ColdPool) (pc count : Nat)
    (ok : (ColdPool.appendRun.go p last 0 pool pc count n).2 = true) :
    ∃ toks, RunOver p last pc toks ∧ Issued pool toks (ColdPool.appendRun.go p last 0 pool pc count n).1 := by
  induction n generalizing pool pc count with
  | zero => contradiction
  | succ n ih =>
    rw [ColdPool.appendRun.go] at ok ⊢
    split
    · rename_i past
      rw [ite_eq_left past] at ok
      split at ok
      · rename_i he
        rw [ite_eq_left he]
        simp only [beq_self_eq_true, Bool.and_true, beq_iff_eq] at he
        subst he
        exact ⟨[], .stop, .stop pool⟩
      · cases ok
    · rename_i inside
      rw [ite_eq_right inside] at ok
      cases h : decodeColdIrSlot p pc false with
      | error => simp [inline, h] at ok
      | ok a =>
        have hp : pc < p.numSlots := by
          unfold decodeColdIrSlot at h
          split at h
          · contradiction
          · omega
        rcases a with ⟨stride, pair⟩
        simp only [inline, h, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok ⊢
        cases pair with
        | none => contradiction
        | some tok =>
          obtain ⟨w, lit⟩ := tok
          obtain ⟨rest, path, writes⟩ := ih ((pool.intern w lit).1.pushRef (pool.intern w lit).2) (pc + stride) (count + 1) ok
          exact ⟨(w, lit) :: rest, .next hp (by omega) h path, .next writes⟩

/-- A slot of a slice the stepper is proved for: one instruction, or a macro that is its words. -/
def KnownAt (p : PackedIrProg) (q : Nat) : Prop := unitSlot (p.getSlot q) = true ∨ ∃ toks, MacroAt p q toks

/-- A slot of a slice whose replay is the slice's own steps: one instruction, or a macro inside the slice. -/
abbrev Whole (p : PackedIrProg) (last q : Nat) : Prop := MacroIn p last q

theorem Whole.known {p : PackedIrProg} {last q : Nat} (h : Whole p last q) : KnownAt p q := h.imp id fun ⟨toks, h, _⟩ => ⟨toks, h⟩

/-- **The words of a macro inside a run**: all of them. -/
theorem run_split {p : PackedIrProg} {last : Nat} : ∀ (E : List Token) {pc : Nat} {toks : List Token}, WordsAt p pc E → pc + E.length ≤ last →
    RunOver p last pc toks → ∃ rest, toks = E ++ rest ∧ RunOver p last (pc + E.length) rest
  | [], pc, toks, _, _, h => ⟨toks, rfl, h⟩
  | e :: E, pc, toks, ⟨_, d, w⟩, hl, h => by
    rw [List.length_cons] at hl
    cases h with
    | stop => omega
    | next lt hlt dec tail =>
      rw [d] at dec
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at dec
      obtain ⟨rfl, rfl⟩ := dec
      obtain ⟨r, h1, h2⟩ := run_split E w (by omega) tail
      exact ⟨r, by rw [h1]; rfl, by rw [List.length_cons, show pc + (E.length + 1) = pc + 1 + E.length by omega]; exact h2⟩

theorem known_tok {p : PackedIrProg} (hop : OperandWf p) {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots)
    (hk : KnownAt p pc) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : ColdTok p.version tok :=
  cold_tok hop lt (hk.imp id .inl) dec

/-- A slot of one instruction charges one unit. -/
theorem unit_cost {p : PackedIrProg} {pc stride : Nat} {tok : Token} (hu : unitSlot (p.getSlot pc) = true)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : (p.getSlot pc).maxCu = 1 := by
  obtain ⟨-, ⟨i, hi, he⟩ | ⟨-, ⟨c, e, hc⟩ | ⟨ws, wr, bs, o, sp, e⟩⟩⟩ := slot_word hu dec
  · revert hi
    generalize p.getSlot pc = op
    intro hi
    cases op <;> simp only [slotInsn, Option.some.injEq, reduceCtorEq] at hi <;> rfl
  · rw [e]
    have hc' : c.toNat ≤ 1 := hc
    have : c = 0 ∨ c = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with h | h
      · exact .inl (UInt8.toNat_inj.mp h)
      · exact .inr (UInt8.toNat_inj.mp h)
    rcases this with rfl | rfl <;> rfl
  · rw [e]; rfl

theorem run_toks {p : PackedIrProg} (hop : OperandWf p) {last pc : Nat} {toks : List Token} (hr : RunOver p last pc toks)
    (hk : ∀ q, pc ≤ q → q < last → KnownAt p q) : ∀ t ∈ toks, ColdTok p.version t := by
  induction hr with
  | stop => intro t ht; cases ht
  | @next pc stride tok rest lt hlt dec _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact known_tok hop lt (hk pc (Nat.le_refl _) hlt) dec
    · exact ih (fun q h1 h2 => hk q (by omega) h2) t ht

#trjitt_verify_axioms run_of_success
#trjitt_verify_axioms run_toks

end Trjitt.Backend.X64ColdSlice
