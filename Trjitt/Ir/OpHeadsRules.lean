import Trjitt.Ir.OperandWfPasses
import Trjitt.Backend.OpHeads
import Trjitt.Ir.TargetIrWf

/-!
# Control flow inside a fused span

What the rules of the macro and branch fusion say about the slots they cover, `RuleFlow`: the new operation is as
long as the span, the span is whole one-slot operations, control enters each inner slot from inside the span as
often as `diamondInteriorSafe` counts, and a fused branch goes where the last slot of the span goes.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf Trjitt.Backend.Reach

/-- Edges into inner slot `k` from inside the span at `pc`: one, or two if `k = d`. -/
def Into (p : PackedIrProg) (pc span d k : Nat) : Prop :=
  (∃ j, j < span ∧ HasFlowEdge p (pc + j) (pc + k)) ∧
  (k = d → ∃ i j, i < span ∧ j < span ∧ i ≠ j ∧ HasFlowEdge p (pc + i) (pc + k) ∧ HasFlowEdge p (pc + j) (pc + k))

/-- Interior leaders are cleared, or there are none. -/
def Clears (p : PackedIrProg) (fl : ProgFlags) (pc n : Nat) (clr : Bool) : Prop :=
  clr = !fl.hasCallReg ∨ noInteriorLeaders p pc (n - 1) = true

/-- The span of a rewrite, `n` slots long, and the operation put in its place. Slot `d` is entered twice. -/
structure SpanFlow (p : PackedIrProg) (pc : Nat) (op : IrOpView) (n d : Nat) : Prop where
  stride : op.slotStride = n
  /-- The first slot hands on to the second, so it is neither a call nor a syscall. -/
  head   : HasFlowEdge p pc (pc + 1)
  unit   : ∀ j, j < n → (p.getSlot (pc + j)).slotStride = 1
  into   : ∀ k, 1 ≤ k → k < n → Into p pc n d k
  branch : op.isBlockTerminator = true → d = 0 ∧ (∀ k, k + 1 < n → HasFlowEdge p (pc + k) (pc + k + 1)) ∧ 2 ≤ n ∧
    ∀ q i, i ∈ starts q pc op → i = pc + n ∨ HasFlowEdge p (pc + (n - 1)) i

/-- The rules that check `diamondInteriorSafe` on their own. -/
def isDiamond : IrOpView → Bool
  | .macroOp .u128Add .. | .macroOp .u128Sub .. | .macroOp .satSub64 .. | .macroOp .uMin64 .. | .macroOp .uMax64 ..
  | .macroOp .boolCset64 .. | .macroOp .csel64 .. => true
  | _ => false

/-- **What every rule of the scanner satisfies.** -/
def RuleFlow (p : PackedIrProg) (fl : ProgFlags) (flow : ExactFlow) (pc : Nat) (op : IrOpView) (n : Nat) (clr : Bool) : Prop :=
  Clears p fl pc n clr ∧ ∃ d, SpanFlow p pc op n d ∧
    (diamondInteriorSafe p flow pc n d = true ∨ (d = 0 ∧ isDiamond op = false))

/-- A slot that goes on to the next one. -/
def Falls1 (p : PackedIrProg) (q : Nat) : Prop := (p.getSlot q).slotStride = 1 ∧ HasFlowEdge p q (q + 1)

theorem falls1_of {p : PackedIrProg} {q : Nat} {op : IrOpView} (h : p.getSlot q = op) (hs : op.slotStride = 1)
    (hf : ∀ P : PackedIrProg, P.getSlot q = op → HasFlowEdge P q (q + 1)) : Falls1 p q := ⟨h ▸ hs, hf p h⟩

/-- Neither the new operation nor the first slot it covers is a call. -/
theorem SpanFlow.noCall {p : PackedIrProg} {pc n d : Nat} {op : IrOpView} (h : SpanFlow p pc op n d) :
    op.isCall = false ∧ (p.getSlot pc).isCall = false := by
  refine ⟨?_, ?_⟩
  · have h1 := h.stride
    have h2 := h.branch
    cases op with
    | callImm | callReg | callSyscall => have := (h2 rfl).2.2.1; have h1 : 1 = n := h1; omega
    | _ => rfl
  · have h := h.head
    unfold HasFlowEdge at h
    cases ho : p.getSlot pc with
    | callImm | callReg | callSyscall => rw [ho] at h; exact h.elim
    | _ => rfl

theorem head_of {p : PackedIrProg} {pc n : Nat} (h0 : 0 < n) (hf : ∀ j, j < n → Falls1 p (pc + j)) : HasFlowEdge p pc (pc + 1) := (hf 0 h0).2

/-- Straight-line spans. -/
theorem spanFlow_line {p : PackedIrProg} {pc n : Nat} {op : IrOpView} (hs : op.slotStride = n)
    (hf : ∀ j, j < n → Falls1 p (pc + j)) (ht : op.isBlockTerminator = false) : SpanFlow p pc op n 0 where
  stride := hs
  head := head_of (hs ▸ op.slotStride_pos) hf
  unit := fun j hj => (hf j hj).1
  into := fun k h1 h2 => ⟨⟨k - 1, by omega, by
    have := (hf (k - 1) (by omega)).2
    rwa [show pc + (k - 1) + 1 = pc + k by omega] at this⟩, fun h => by omega⟩
  branch := fun h => by rw [ht] at h; cases h

/-- Straight-line spans with a branch at the end. -/
theorem spanFlow_branch {p : PackedIrProg} {pc n : Nat} {op : IrOpView} (hs : op.slotStride = n) (hn : 2 ≤ n)
    (hf : ∀ j, j < n → Falls1 p (pc + j))
    (hb : ∀ q i, i ∈ starts q pc op → i = pc + n ∨ HasFlowEdge p (pc + (n - 1)) i) : SpanFlow p pc op n 0 where
  stride := hs
  head := head_of (hs ▸ op.slotStride_pos) hf
  unit := fun j hj => (hf j hj).1
  into := fun k h1 h2 => ⟨⟨k - 1, by omega, by
    have := (hf (k - 1) (by omega)).2
    rwa [show pc + (k - 1) + 1 = pc + k by omega] at this⟩, fun h => by omega⟩
  branch := fun _ => ⟨rfl, fun k hk => (hf k (by omega)).2, hn, hb⟩

/-- The slots of `cond ? b : a`: branch over the first move, move, jump over the second, move. -/
theorem spanFlow_ifElse {p : PackedIrProg} {pc : Nat} {op : IrOpView} (hs : op.slotStride = 4)
    (h0 : Falls1 p pc) (h1 : Falls1 p (pc + 1)) (h2 : (p.getSlot (pc + 2)).slotStride = 1)
    (h3 : (p.getSlot (pc + 3)).slotStride = 1) (hj : HasFlowEdge p pc (pc + 3)) (ht : op.isBlockTerminator = false) :
    SpanFlow p pc op 4 0 where
  stride := hs
  head := h0.2
  unit := fun j hj => by
    rcases j with _ | _ | _ | _ | j
    · exact h0.1
    · exact h1.1
    · exact h2
    · exact h3
    · omega
  into := fun k k1 k2 => by
    refine ⟨?_, fun h => by omega⟩
    rcases k with _ | _ | _ | _ | k
    · omega
    · exact ⟨0, by omega, h0.2⟩
    · exact ⟨1, by omega, h1.2⟩
    · exact ⟨0, by omega, hj⟩
    · omega
  branch := fun h => by rw [ht] at h; cases h

/-- A straight span whose slot `i` also skips the slot behind it. -/
theorem spanFlow_skip {p : PackedIrProg} {pc n : Nat} {op : IrOpView} (i : Nat) (hs : op.slotStride = n)
    (hf : ∀ j, j < n → Falls1 p (pc + j)) (hi : i + 2 < n) (hj : HasFlowEdge p (pc + i) (pc + i + 2))
    (ht : op.isBlockTerminator = false) : SpanFlow p pc op n (i + 2) where
  stride := hs
  head := head_of (by omega) hf
  unit := fun j hj => (hf j hj).1
  into := fun k h1 h2 => by
    have e : HasFlowEdge p (pc + (k - 1)) (pc + k) := by
      have := (hf (k - 1) (by omega)).2
      rwa [show pc + (k - 1) + 1 = pc + k by omega] at this
    refine ⟨⟨k - 1, by omega, e⟩, fun h => ?_⟩
    subst h
    exact ⟨i, i + 2 - 1, by omega, by omega, by omega, hj, e⟩
  branch := fun h => by rw [ht] at h; cases h

theorem below1 {P : Nat → Prop} (h0 : P 0) : ∀ j, j < 1 → P j := fun j h => by
  obtain rfl : j = 0 := by omega
  exact h0

theorem below2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, j < 2 → P j := fun j h => by
  rcases j with _ | _ | j <;> first | assumption | omega

theorem below3 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, j < 3 → P j := fun j h => by
  rcases j with _ | _ | _ | j <;> first | assumption | omega

theorem below4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, j < 4 → P j := fun j h => by
  rcases j with _ | _ | _ | _ | j <;> first | assumption | omega

theorem below5 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ j, j < 5 → P j := fun j h => by
  rcases j with _ | _ | _ | _ | _ | j <;> first | assumption | omega

theorem falls1_or {p : PackedIrProg} {q : Nat} {a b : IrOpView} (h : p.getSlot q = a ∨ p.getSlot q = b)
    (ha : p.getSlot q = a → Falls1 p q) (hb : p.getSlot q = b → Falls1 p q) : Falls1 p q := h.elim ha hb

theorem stride1_of {p : PackedIrProg} {q : Nat} {op : IrOpView} (h : p.getSlot q = op) (hs : op.slotStride = 1) :
    (p.getSlot q).slotStride = 1 := h ▸ hs

theorem stride1_or {p : PackedIrProg} {q : Nat} {a b : IrOpView} (h : p.getSlot q = a ∨ p.getSlot q = b)
    (ha : a.slotStride = 1) (hb : b.slotStride = 1) : (p.getSlot q).slotStride = 1 :=
  h.elim (fun h => h ▸ ha) (fun h => h ▸ hb)

theorem jump_one (q : Nat) {off : Int16} (h : off.toInt = 1) : jumpTargetPc q off = q + 2 := by
  unfold jumpTargetPc; omega

theorem jump_two (q : Nat) {off : Int16} (h : off.toInt = 2) : jumpTargetPc q off = q + 3 := by
  unfold jumpTargetPc; omega

theorem pubkey_off (x : Int16) : Int16.ofUInt16 x.toUInt16.toUInt32.toUInt16 = x := by
  simp

/-- The first edge of a branch by a known distance. -/
theorem edge_of {p : PackedIrProg} {q t : Nat} {op : IrOpView} (h : p.getSlot q = op)
    (he : ∀ P : PackedIrProg, P.getSlot q = op → HasFlowEdge P q t) : HasFlowEdge p q t := he p h

theorem below16 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ j, j < 16 → P j := fun j h => by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | assumption | omega

theorem edge_or {p : PackedIrProg} {q t : Nat} {a b : IrOpView} (h : p.getSlot q = a ∨ p.getSlot q = b)
    (ha : p.getSlot q = a → HasFlowEdge p q t) (hb : p.getSlot q = b → HasFlowEdge p q t) : HasFlowEdge p q t := h.elim ha hb

theorem slot_ite {p : PackedIrProg} {q : Nat} {a b : IrOpView} {c : Bool} (h : p.getSlot q = if c then a else b) :
    p.getSlot q = a ∨ p.getSlot q = b := by
  cases c
  · exact .inr h
  · exact .inl h

theorem dec1_or {p : PackedIrProg} {q : Nat} {a b : IrOpView} {c : Prop} (h : p.getSlot q = a ∨ (c ∧ p.getSlot q = b)) :
    p.getSlot q = a ∨ p.getSlot q = b := h.imp_right And.right

macro "falls1" : tactic => `(tactic| (
  refine falls1_of (by assumption) ?_ ?_
  · rfl
  · intro P h
    unfold HasFlowEdge
    rw [h]
    first | rfl | exact Or.inr rfl))

/-- `Falls1` of a slot some hypothesis describes. -/
macro "falls" : tactic => `(tactic| (try rw [Nat.add_zero]) <;> first
  | falls1
  | (refine falls1_or (by assumption) (fun _ => ?_) (fun _ => ?_) <;> falls1; done)
  | (refine falls1_or (slot_ite (by assumption)) (fun _ => ?_) (fun _ => ?_) <;> falls1; done)
  | (refine falls1_or (dec1_or (by assumption)) (fun _ => ?_) (fun _ => ?_) <;> falls1; done))

/-- A branch by two or three slots. -/
macro "jumps1" : tactic => `(tactic| (
  refine edge_of (by assumption) (fun P h => ?_)
  unfold HasFlowEdge
  rw [h]
  refine Or.inl ?_
  first | exact (jump_one _ rfl).symm | exact (jump_two _ rfl).symm))

macro "jumps" : tactic => `(tactic| (try rw [Nat.add_zero]) <;> first
  | jumps1
  | (refine edge_or (by assumption) (fun _ => ?_) (fun _ => ?_) <;> jumps1; done)
  | (refine edge_or (slot_ite (by assumption)) (fun _ => ?_) (fun _ => ?_) <;> jumps1; done))

macro "each_falls" : tactic => `(tactic| first
  | (refine below1 ?_ <;> falls; done)
  | (refine below2 ?_ ?_ <;> falls; done)
  | (refine below3 ?_ ?_ ?_ <;> falls; done)
  | (refine below4 ?_ ?_ ?_ ?_ <;> falls; done)
  | (refine below5 ?_ ?_ ?_ ?_ ?_ <;> falls; done))

/-- A straight-line rule that checked its interior leaders. -/
macro "line_rule" : tactic => `(tactic| (
  refine ⟨.inr ?_, 0, spanFlow_line rfl ?_ rfl, .inr ⟨rfl, rfl⟩⟩
  · first | assumption | rfl
  · each_falls))

macro "line_diamond" : tactic => `(tactic| (
  refine ⟨.inl rfl, 0, spanFlow_line rfl ?_ rfl, .inl ?_⟩
  · each_falls
  · assumption))

macro "unit" : tactic => `(tactic| first
  | exact stride1_of (by assumption) rfl
  | exact stride1_or (by assumption) rfl rfl)

macro "if_else" : tactic => `(tactic| (
  refine ⟨.inl rfl, 0, spanFlow_ifElse rfl ?_ ?_ ?_ ?_ ?_ rfl, .inl ?_⟩
  · falls
  · falls
  · unit
  · unit
  · jumps
  · assumption))

macro "skip1" : tactic => `(tactic| (
  refine ⟨.inl rfl, 3, spanFlow_skip 1 rfl ?_ ?_ ?_ rfl, .inl ?_⟩
  · each_falls
  · change 1 + 2 < 4; decide
  · jumps
  · assumption))

macro "skip0" : tactic => `(tactic| (
  refine ⟨.inl rfl, 2, spanFlow_skip 0 rfl ?_ ?_ ?_ rfl, .inl ?_⟩
  · each_falls
  · change 0 + 2 < 4; decide
  · jumps
  · assumption))

theorem matchWinLoadPair64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {win : WinExpect × WinExpect} {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc} (h : matchWinLoadPair64 p1 fl m live pc win hw = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchWinLoadPair64 at h
  peel
  all_goals first | line_rule

theorem matchWinStorePair64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {win : WinExpect × WinExpect} {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc} (h : matchWinStorePair64 p1 fl m live pc win hw = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchWinStorePair64 at h
  peel
  all_goals first | line_rule

theorem matchRot64Imm_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchRot64Imm p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchRot64Imm at h
  peel
  all_goals first | line_rule

theorem matchRot32Imm_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchRot32Imm p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchRot32Imm at h
  peel
  all_goals first | line_rule

theorem matchSatSub64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchSatSub64 p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchSatSub64 at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchUMin64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchUMin64 p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchUMin64 at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchUMax64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchUMax64 p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchUMax64 at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchCsel64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchCsel64 p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchCsel64 at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchZextShift64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchZextShift64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchZextShift64 at h
  peel
  all_goals first | line_rule

theorem matchSextShift64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchSextShift64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchSextShift64 at h
  peel
  all_goals first | line_rule

theorem matchUbfx64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchUbfx64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchUbfx64 at h
  peel
  all_goals first | line_rule

theorem matchShiftAdd64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchShiftAdd64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchShiftAdd64 at h
  peel
  all_goals first | line_rule

theorem matchLeaImm64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchLeaImm64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchLeaImm64 at h
  peel
  all_goals first | line_rule

theorem matchBoolCset64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchBoolCset64 p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchBoolCset64 at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchU128Add_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchU128Add p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchU128Add at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchU128Sub_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchU128Sub p1 fl m live flow pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchU128Sub at h
  peel
  all_goals first | line_diamond | if_else | (split_ands; subst_vars; first | skip1 | skip0 | line_diamond | if_else)

theorem matchConstUdiv64_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchConstUdiv64 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchConstUdiv64 at h
  peel
  all_goals first | line_rule

theorem matchConstUdiv32_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchConstUdiv32 p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchConstUdiv32 at h
  peel
  all_goals first | line_rule

theorem matchFusedCmpBranch_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {r : CertifiedSpanRule p1 fl m live pc} (h : matchFusedCmpBranch p1 fl m live pc = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchFusedCmpBranch at h
  peel
  all_goals
    refine ⟨.inr (by assumption), 0, spanFlow_branch rfl (Nat.le_refl 2) ?_ (fun q i hi => ?_), .inr ⟨rfl, rfl⟩⟩
    · each_falls
    rcases List.mem_cons.mp hi with hi | hi
    · refine .inr ?_
      show HasFlowEdge p1 (pc + 1) i
      refine edge_of (by assumption) (fun P h => ?_)
      unfold HasFlowEdge
      rw [h]
      exact .inl hi
    · exact .inl (List.mem_singleton.mp hi)

theorem matchPubkeyEqBranch_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} (flow : ExactFlow) {pc : Nat}
    {win : WinExpect × WinExpect} {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc} (h : matchPubkeyEqBranch p1 fl m live pc win hw = some r) :
    RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold matchPubkeyEqBranch at h
  peel
  refine ⟨.inr (by assumption), 0, spanFlow_branch rfl (show 2 ≤ 16 by decide) ?_ (fun q i hi => ?_), .inr ⟨rfl, rfl⟩⟩
  · refine below16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> falls
  · rcases List.mem_cons.mp hi with hi | hi
    · refine .inr ?_
      show HasFlowEdge p1 (pc + 15) i
      refine edge_of (by assumption) (fun P h => ?_)
      unfold HasFlowEdge
      rw [h]
      refine .inl (hi.trans ?_)
      rw [pubkey_off]
      unfold jumpTargetPc
      show ((pc : Int) + 16 + _).toNat = _
      omega
    · exact .inl (List.mem_singleton.mp hi)

set_option hygiene false in
/-- Send `h : dispatcher = some r` to the lemma of the rule that produced `r`. -/
macro "dispatch_flow" : tactic => `(tactic|
  repeat' (first
    | (injection h; done)
    | (guard_lhs_head Trjitt.Ir.matchWinLoadPair64; exact matchWinLoadPair64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchWinStorePair64; exact matchWinStorePair64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchRot64Imm; exact matchRot64Imm_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchRot32Imm; exact matchRot32Imm_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchSatSub64; exact matchSatSub64_flow h)
    | (guard_lhs_head Trjitt.Ir.matchUMin64; exact matchUMin64_flow h)
    | (guard_lhs_head Trjitt.Ir.matchUMax64; exact matchUMax64_flow h)
    | (guard_lhs_head Trjitt.Ir.matchCsel64; exact matchCsel64_flow h)
    | (guard_lhs_head Trjitt.Ir.matchZextShift64; exact matchZextShift64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchSextShift64; exact matchSextShift64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchUbfx64; exact matchUbfx64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchShiftAdd64; exact matchShiftAdd64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchLeaImm64; exact matchLeaImm64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchBoolCset64; exact matchBoolCset64_flow h)
    | (guard_lhs_head Trjitt.Ir.matchU128Add; exact matchU128Add_flow h)
    | (guard_lhs_head Trjitt.Ir.matchU128Sub; exact matchU128Sub_flow h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv64; exact matchConstUdiv64_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchConstUdiv32; exact matchConstUdiv32_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchFusedCmpBranch; exact matchFusedCmpBranch_flow flow h)
    | (guard_lhs_head Trjitt.Ir.matchPubkeyEqBranch; exact matchPubkeyEqBranch_flow flow h)
    | (guard_lhs_head Trjitt.Ir.orElseCert
       have h' := orElseCert_eq_some h; clear h; rcases h' with h | h)
    | whnf_lhs))

theorem scanCandidate_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {win : WinExpect × WinExpect} {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : scanCandidate p1 fl m live flow pc win hw = some r) : RuleFlow p1 fl flow pc r.op2 r.span r.clrInteriorLeaders := by
  unfold scanCandidate at h
  split at h
  all_goals dispatch_flow

/-- **A rule that fires** covers a span no edge enters from outside, by the edge counts of `flow`. -/
theorem scanMacroAt_flow {p1 : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}
    {win : WinExpect × WinExpect} {hw : win = winSpecAt p1 pc} {r : CertifiedSpanRule p1 fl m live pc}
    (h : scanMacroAt p1 fl m live flow pc win hw = some r) :
    Clears p1 fl pc r.span r.clrInteriorLeaders ∧ ∃ d, SpanFlow p1 pc r.op2 r.span d ∧
      diamondInteriorSafe p1 flow pc r.span d = true := by
  unfold scanMacroAt at h
  obtain ⟨r0, hr0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hc, d, hs, hd⟩ := scanCandidate_flow hr0
  have plain : (if diamondInteriorSafe p1 flow pc r0.span 0 then some r0 else none) = some r → isDiamond r0.op2 = false →
      Clears p1 fl pc r.span r.clrInteriorLeaders ∧ ∃ d, SpanFlow p1 pc r.op2 r.span d ∧
        diamondInteriorSafe p1 flow pc r.span d = true := fun h hn => by
    split at h
    · rename_i hsafe
      injection h with h; subst h
      rcases hd with hd | ⟨rfl, -⟩
      · exact ⟨hc, d, hs, hd⟩
      · exact ⟨hc, 0, hs, hsafe⟩
    · cases h
  have own : some r0 = some r → isDiamond r0.op2 = true →
      Clears p1 fl pc r.span r.clrInteriorLeaders ∧ ∃ d, SpanFlow p1 pc r.op2 r.span d ∧
        diamondInteriorSafe p1 flow pc r.span d = true := fun h hn => by
    injection h with h; subst h
    rcases hd with hd | ⟨-, hd⟩
    · exact ⟨hc, d, hs, hd⟩
    · rw [hn] at hd; cases hd
  cases ho : r0.op2 with
  | macroOp k =>
    simp only [ho] at h
    cases k <;> first | exact own h (by rw [ho]; rfl) | exact plain h (by rw [ho]; rfl)
  | _ =>
    simp only [ho] at h
    exact plain h (by rw [ho]; rfl)

#trjitt_verify_axioms scanMacroAt_flow

end Trjitt.Ir
