import Trjitt.Backend.X64ColdBroke

/-!
# The words of a replayed slice

`run_of_success`: what the pool appends for a slice is one reference per slot, up to the slice's end exactly. `run_toks`: the
stepper knows every one of these words, for slots of one instruction and for the loads and ALU slots of a pubkey comparison.
-/

namespace Trjitt.Backend.X64ColdSlice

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
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_mov32ri emitItems_append)
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ColdMacro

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

/-- A slot whose word the stepper is proved for: one instruction to the guest, or the head of a pubkey comparison. -/
def Known : IrOpView → Bool
  | .macroOp .pubkeyEqBranch 16 0 0 _ _ _ _ _ _ => true
  | op => unitSlot op

/-- A slot of a slice the stepper is proved for: a `Known` one, or a macro that is its words. -/
def KnownAt (p : PackedIrProg) (q : Nat) : Prop := Known (p.getSlot q) = true ∨ ∃ toks, MacroAt p q toks

/-- A slot of a slice whose replay is the slice's own steps: one instruction, or a macro inside the slice. -/
abbrev Whole (p : PackedIrProg) (last q : Nat) : Prop := MacroIn p last q

theorem Whole.known {p : PackedIrProg} {last q : Nat} (h : Whole p last q) : KnownAt p q := by
  rcases h with h | ⟨toks, h, -⟩
  · refine .inl ?_
    unfold Known; split
    · rfl
    · exact h
  · exact .inr ⟨toks, h⟩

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

theorem getSlot_lt {p : PackedIrProg} (hw : PackedIrWf p) {pc : Nat} (h : p.getSlot pc ≠ .empty) : pc < p.numSlots := by
  refine Classical.byContradiction fun hn => h ?_
  have hs := hw.slotsSize
  have hr : p.getSlotRaw pc = (0, 0) := by
    unfold PackedIrProg.getSlotRaw
    dsimp only
    rw [ite_eq_right (by omega)]
  unfold PackedIrProg.getSlot
  rw [hr]
  decide +kernel

theorem decode_pubkey {p : PackedIrProg} {pc : Nat} (lt : pc < p.numSlots) {r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : p.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1) : decodeColdIrSlot p pc false =
      match p.getSlot (pc + 1), p.getSlot (pc + 2), p.getSlot (pc + 3) with
      | .fastWinLoad _ .b8 other _ _ _, .alu64Reg .xor x y, .fastWinLoad _ .b8 _ base off _ =>
        let dst := if x == other then y else x
        let first := Int16.ofInt (off.toInt - 8)
        if first.toInt == off.toInt - 8 then .ok (1, encodeColdInsn p.version (.ldx .b8 dst base first))
        else .ok (16, none)
      | _, _, _ => .ok (16, none) := by
  unfold decodeColdIrSlot
  rw [ite_eq_right (by omega), hs]
  rfl

/-- The word of a pubkey comparison's head is its first load. -/
theorem pubkey_tok {p : PackedIrProg} (hw : PackedIrWf p) (hop : OperandWf p) {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots)
    (hk : Known (p.getSlot pc) = true) (hu : ¬ unitSlot (p.getSlot pc) = true)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) :
    ∃ i, RegsIn i ∧ encodeColdInsn p.version i = some tok ∧ stride = i.slots := by
  have hx : ∃ r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1 := by
    revert hk hu
    generalize p.getSlot pc = op
    intro hk hu
    unfold Known at hk
    split at hk
    · exact ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd hk hu
  obtain ⟨r0, r1, r2, r3, a0, a1, hs⟩ := hx
  rw [decode_pubkey lt hs] at dec
  split at dec
  · rename_i ws1 other b1 o1 d1 x y ws3 d3 base off d3' e1 e2 e3
    dsimp only at dec
    generalize hd : (if (x == other) = true then y else x) = dst at dec
    split at dec
    · simp only [Except.ok.injEq, Prod.mk.injEq] at dec
      have l2 := getSlot_lt hw (pc := pc + 2) (by rw [e2]; simp)
      have l3 := getSlot_lt hw (pc := pc + 3) (by rw [e3]; simp)
      have k2 := hop _ l2
      have k3 := hop _ l3
      rw [e2] at k2
      rw [e3] at k3
      simp only [IrOpView.operandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at k2 k3
      refine ⟨.ldx .b8 dst base _, ?_, dec.2, dec.1.symm⟩
      have hx : x.toNat < 11 ∧ y.toNat < 11 := by
        obtain ⟨⟨a1, a2⟩, -⟩ := k2
        constructor
        · first | omega | (rcases a1 with a1 | a1 <;> first | omega | (rw [a1]; decide))
        · omega
      refine ⟨?_, by omega⟩
      rw [← hd]
      split
      · exact hx.2
      · exact hx.1
    · cases dec
  · cases dec

theorem known_tok {p : PackedIrProg} (hw : PackedIrWf p) (hop : OperandWf p) {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots)
    (hk : KnownAt p pc) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : ColdTok p.version tok := by
  rcases hk with hk | ⟨toks, hM⟩
  case inr =>
    obtain ⟨-, rest, rfl⟩ := macro_head hM dec
    exact hM.valid _ List.mem_cons_self
  by_cases hu : unitSlot (p.getSlot pc) = true
  · obtain ⟨-, ⟨i, hi, he⟩ | ⟨rfl, -⟩⟩ := slot_word hu dec
    · have hr := slot_regs (hop _ lt) hi
      exact .insn (by cases i <;> exact hr) he
    · exact .nop
  · obtain ⟨i, hi, he, -⟩ := pubkey_tok hw hop lt hk hu dec
    exact .insn hi he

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

theorem run_toks {p : PackedIrProg} (hw : PackedIrWf p) (hop : OperandWf p) {last pc : Nat} {toks : List Token} (hr : RunOver p last pc toks)
    (hk : ∀ q, pc ≤ q → q < last → KnownAt p q) : ∀ t ∈ toks, ColdTok p.version t := by
  induction hr with
  | stop => intro t ht; cases ht
  | @next pc stride tok rest lt hlt dec _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact known_tok hw hop lt (hk pc (Nat.le_refl _) hlt) dec
    · exact ih (fun q h1 h2 => hk q (by omega) h2) t ht

#trjitt_verify_axioms run_of_success
#trjitt_verify_axioms run_toks

end Trjitt.Backend.X64ColdSlice
