-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.DomWindowHoist
import Trjitt.Ir.FastFrontend
import Std.Data.TreeSet.Basic
import Trjitt.Backend.X64EmitOps

/-!
# Redundant definitions on natural loops

Dominance and the loop body select opportunities. Soundness depends only on a backwards
slice of the *all-slot* control flow. A cycle closes on a previously visited obligation.
Each incoming path must either establish the same expression or carry it unchanged.
This also tracks invalidation of any cached window based on the destination.

A narrow move becomes a one-CU nop. A wide operation must keep its PC stride, CU cost
and short-fuel observations. The existing fixed-price unsigned division by one is an
identity with an explicit span and zero x64 instruction bytes (wide_zero_bytes).
Run after fusion. As with other macros, check cold replay eligibility separately.
-/

namespace Trjitt.Ir.LoopLicm

open Trjitt.Sbpf Trjitt.Backend

set_option autoImplicit false

structure Loop where
  header : Nat
  latches : List Nat
  blocks : List Nat
  entries : List Nat
  deriving Inhabited

structure Graph where
  cfg : CfgSummary
  dom : RpoDomInfo
  ops : Array (Array Nat)
  preds : Array (List Nat)
  loops : Array Loop
  deriving Inhabited

def bounds (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (s, e, m) := partitionBlocksLoop (Reach.directView p) n 0 #[] #[] (zeroByteArray (4*n))
  { (default : CfgSummary) with numBlocks := s.size, blockStart := s, blockEnd := e, pcToBlock := m }

private def dominates (d : RpoDomInfo) (h : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, b =>
    if b == h then true else if b ≥ d.numBlocks then false
    else dominates d h k (d.getIdom b).toNat

-- Ordered membership keeps the logical pass executable in the kernel.
-- Hash buckets use a platform-dependent USize. Neither set is iterated.
private def collect (preds : Array (List Nat)) :
    Nat → List Nat → Std.TreeSet Nat → List Nat → List Nat
  | _, [], _, out => out
  | 0, _::_, _, _ => []
  | k+1, b::todo, seen, out =>
    if seen.contains b then collect preds k todo seen out
    else collect preds k (preds[b]! ++ todo) (seen.insert b) (b::out)

-- Keep the packed decoder out of each inner iteration's generated code.
@[noinline] private def readSlot (p : PackedIrProg) (pc : Nat) : IrOpView := p.getSlot pc

private def blockOps (p : PackedIrProg) (endPc : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, out => out
  | k+1, pc, out =>
    if pc ≥ endPc then out else
    blockOps p endPc k (pc + (readSlot p pc).slotStride) (out.push pc)

/-- Direct calls contribute only their continuation to the intraprocedural CFG.
    Combine all latches dominated by a common header before checking any definition. -/
def graph (p : PackedIrProg) : Graph := Id.run do
  let cfg := bounds p
  let n := cfg.numBlocks
  let d := computeRpoIdom p cfg (buildExactFlow p cfg)
  let mut ops := Array.emptyWithCapacity n
  let mut preds := Array.replicate n ([] : List Nat)
  let mut latches := Array.replicate n ([] : List Nat)
  let live := Reach.mask p cfg
  for b in [:n] do
    let s := cfg.blockStart[b]!.toNat
    let e := cfg.blockEnd[b]!.toNat
    let pcs := blockOps p e (e-s) s #[]
    ops := ops.push pcs
    if pcs.isEmpty || !Reach.keep live s then continue
    let q := pcs.back!
    let op := readSlot p q
    let next := match op with
      | .callImm .. | .callReg .. => [q+1]
      | _ => Reach.successors q op
    for t in next.eraseDups do
      let h := (cfg.blockOfPc t).toNat
      if h < n then
        preds := preds.modify h (b :: ·)
        if Trjitt.FastByteSlab.baReadU32LE d.rpoPos (4*h) ≤
            Trjitt.FastByteSlab.baReadU32LE d.rpoPos (4*b) && dominates d h (n+1) b then
          latches := latches.modify h (b :: ·)
  let mut loops := #[]
  for h in [:n] do
    let back := latches[h]!
    if !back.isEmpty then
      let body := collect preds (3*n+1) back ((∅ : Std.TreeSet Nat).insert h) [h]
      if !body.isEmpty then
        loops := loops.push (Loop.mk h back body (preds[h]!.filter fun b => !back.contains b))
  return ⟨cfg, d, ops, preds, loops⟩

inductive Value where
  | lit (v : UInt64)
  | addr (src : Reg) (off : UInt32)
  deriving DecidableEq, Repr, Inhabited

structure Fact where
  dst : Reg
  val : Value
  deriving DecidableEq, Repr, Inhabited

def Fact.away (f : Fact) (r : Reg) : Bool :=
  f.dst != r && match f.val with
  | .lit _ => true
  | .addr s _ => s != r

def Fact.ok (f : Fact) : Bool :=
  f.dst.toNat < 10 && match f.val with
  | .lit _ => true
  | .addr s _ => s != f.dst && s.toNat < 11

def gen : IrOpView → Option Fact
  | .alu64Imm .mov d i => some ⟨d, .lit (sext32To64 i)⟩
  | .alu64Reg .mov d s => some ⟨d, .addr s 0⟩
  | .lddw d v => some ⟨d, .lit v⟩
  | .macroOp .leaImm64 2 2 2 d s _ _ off _ => some ⟨d, .addr s off⟩
  | _ => none

def keeps (f : Fact) : IrOpView → Bool
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _
  | .lddw d _ | .endian _ d | .ldx _ d .. | .fastFrameLoad _ d _ | .fastWinLoad _ _ d ..
  | .macroOp .leaImm64 _ _ _ d .. | .fusedCmpBranch _ _ _ _ d .. => f.away d
  | .frameBump .. => f.away 10
  | .nop .. | .ja .. | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg ..
  | .stx .. | .stImm .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | _ => false

def replacement : IrOpView → IrOpView
  | .lddw d _ => .macroOp .constUdiv64 2 1 1 d 0 0 0 0 1
  | .macroOp .leaImm64 sp ct ca d .. => .macroOp .constUdiv64 sp ct ca d 0 0 0 0 1
  | _ => .nop 1

/-- Make every slot a block for ExactFlow, including interior and cold addresses.
    This avoids inferring any predecessor from physical adjacency. -/
def slotCfg (n : Nat) : CfgSummary := Id.run do
  let mut m := zeroByteArray (4*n)
  let mut starts := Array.emptyWithCapacity n
  for i in [:n] do
    m := writeU32LE m (4*i) i.toUInt32
    starts := starts.push i.toUInt32
  return { (default : CfgSummary) with numBlocks := n, blockStart := starts, pcToBlock := m }

structure Analysis where
  p : PackedIrProg
  cfg : CfgSummary
  flow : ExactFlow
  sound : ExactFlowSound p cfg flow
  small : p.numSlots < 2^32

def analyze (p : PackedIrProg) (h : p.numSlots < 2^32) : Analysis :=
  let c := slotCfg p.numSlots
  ⟨p, c, buildExactFlow p c, buildExactFlow_sound p c, h⟩

def incoming (a : Analysis) (x : Nat) : List Nat :=
  let i := (a.cfg.blockOfPc x).toNat
  let q := (a.flow.predPc0Of i).toNat
  if a.flow.inDegOf x == 1 then [q] else [q, (a.flow.predPc1Of i).toNat]

def openAt (a : Analysis) (x : Nat) : Bool :=
  let b := a.cfg.blockOfPc x
  x < a.p.numSlots && a.flow.inDegOf x < 3 && !(a.flow.hasCallReg && a.p.isLeader x) &&
    b != noBlockId && b.toNat < a.cfg.numBlocks && b.toNat < a.cfg.blockStart.size &&
    a.cfg.blockStart[b.toNat]!.toNat == x

/-- Retained macro tails can have syntactic outgoing edges despite having no
    possible hot predecessor. Call targets, returns and indirect entries are excluded. -/
def dead (a : Analysis) (x : Nat) : Bool :=
  openAt a x && a.flow.inDegOf x == 0

def need (a : Analysis) (f : Fact) (x : Nat) : List Nat :=
  (incoming a x).filter fun q => !dead a q && decide (gen (readSlot a.p q) ≠ some f)

/-- Bounded backwards search. Cut only at matching generators. Exhaustion, barriers,
    opaque writes, and any unexamined fan-in fail closed. -/
def trace (a : Analysis) (f : Fact) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | 0, _::_, _ => false
  | k+1, x::todo, seen =>
    if seen.contains x then trace a f k todo seen
    else openAt a x && (need a f x).all (fun q => keeps f (readSlot a.p q)) &&
      trace a f k (need a f x ++ todo) (x::seen)

def isMacro : IrOpView → Bool
  | .macroOp .. => true
  | _ => false

def protectedSlot (p : PackedIrProg) (pc : Nat) : Bool :=
  (1 ≤ pc && isMacro (readSlot p (pc-1))) || (3 ≤ pc && isMacro (readSlot p (pc-3)))

def eligible (a : Analysis) (x : Nat) : Bool :=
  match gen (readSlot a.p x) with
  | none => false
  | some f => f.ok && !protectedSlot a.p x && trace a f 512 [x] []

/-- Candidate discovery is independent of the proof. Grouping by header means that
    an alternate latch writing a source or destination vetoes the entire loop. -/
def candidates (p : PackedIrProg) (g : Graph) : List Nat := Id.run do
  let mut out := []
  let mut seen : Std.TreeSet Nat := ∅
  for l in g.loops do
    if l.entries.isEmpty then continue
    if l.blocks.length > 512 then continue
    let pcs := l.blocks.foldl (fun xs b => xs ++ g.ops[b]!) (#[] : Array Nat)
    if pcs.size > 512 then continue
    for pc in pcs do
      let some f := gen (readSlot p pc) | continue
      if !f.ok || seen.contains pc then continue
      if pcs.all (fun q => let op := readSlot p q; keeps f op || decide (gen op = some f)) then
        seen := seen.insert pc
        out := pc::out
  return out


section Proof

variable {a : Analysis} {p p' : PackedIrProg} {f : Fact} {x q : Nat}
  {sys : SyscallHandler} {st t : PackedIrState} {op : IrOpView}

private theorem incoming_complete (ho : openAt a x = true) (hq : q < a.p.numSlots)
    (he : HasFlowEdge a.p q x) : q ∈ incoming a x := by
  simp only [openAt, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨hx, hd⟩, -⟩, hb⟩, hn⟩, hs⟩, eq⟩ := ho
  have hp := a.sound.edgePos q hq x hx he
  unfold incoming
  dsimp only
  split
  · rename_i h
    exact List.mem_singleton.mpr (a.sound.edgeBlk1 a.small q hq x hx he
      (beq_iff_eq.mp h) _ rfl hb hn hs eq)
  · rename_i h
    simp only [beq_iff_eq] at h
    have h2 : a.flow.inDegOf x = 2 := (by decide : ∀ d : UInt8, 1 ≤ d → d < 3 → d ≠ 1 → d = 2) _ hp hd h
    simpa using a.sound.edgeBlk2 a.small q hq x hx he h2 _ rfl hb hn hs eq

private def Closed (a : Analysis) (f : Fact) (s : List Nat) (x : Nat) : Prop :=
  openAt a x = true ∧ ∀ q ∈ need a f x, keeps f (a.p.getSlot q) = true ∧ q ∈ s

/-- The search constructs a closed set of obligations. The induction hypothesis
    leaves open only the obligations already visited by the caller. -/
private theorem trace_closed {k : Nat} {todo seen : List Nat}
    (h : trace a f k todo seen = true) :
    ∃ s : List Nat, (∀ x ∈ seen, x ∈ s) ∧ (∀ x ∈ todo, x ∈ s) ∧
      ∀ x ∈ s, x ∉ seen → Closed a f s x := by
  induction k generalizing todo seen with
  | zero =>
    cases todo with
    | nil => exact ⟨seen, fun _ m => m, by simp, fun _ m n => False.elim (n m)⟩
    | cons => cases h
  | succ k ih =>
    cases todo with
    | nil => exact ⟨seen, fun _ m => m, by simp, fun _ m n => False.elim (n m)⟩
    | cons y ys =>
      rw [trace] at h
      split at h
      · rename_i hy
        obtain ⟨s, hs, ht, hc⟩ := ih h
        exact ⟨s, hs, List.forall_mem_cons.mpr ⟨hs y (by simpa using hy), ht⟩, hc⟩
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨s, hs, ht, hc⟩ := ih h.2
        refine ⟨s, fun x m => hs x (by simp [m]), List.forall_mem_cons.mpr
          ⟨hs y (by simp), fun x m => ht x (List.mem_append_right _ m)⟩, ?_⟩
        intro x m n
        by_cases e : x = y
        · subst x
          exact ⟨h.1.1, fun q hq => ⟨h.1.2 q hq, ht q (List.mem_append_left _ hq)⟩⟩
        · exact hc x m (by simp [e, n])

def Value.eval (vm : VmState) : Value → UInt64
  | .lit v => v
  | .addr s i => vm.getReg s + sext32To64 (Int32.ofUInt32 i)

private def Clean (d : Reg) (w : Option LiveWindow) : Prop :=
  PackedIrState.invalidateWin w d = w

private def Holds (f : Fact) (st : PackedIrState) : Prop :=
  st.vm.getReg f.dst = f.val.eval st.vm ∧ Clean f.dst st.win0 ∧ Clean f.dst st.win1

private theorem clean_keep {w : Option LiveWindow} {d : Reg} (h : Clean d w) (r : Reg) :
    Clean d (PackedIrState.invalidateWin w r) := by
  cases w with
  | none => rfl
  | some lw => simp only [PackedIrState.invalidateWin]; split <;> first | rfl | exact h

private theorem clean_gen (w : Option LiveWindow) (d : Reg) :
    Clean d (PackedIrState.invalidateWin w d) := by
  cases w <;> simp [Clean, PackedIrState.invalidateWin] <;> split <;> simp_all

private theorem holds_set {r : Reg} (h : Holds f st) (hr : f.away r = true) (v : UInt64) (pc : Nat) :
    Holds f (st.setReg r v pc) := by
  refine ⟨?_, clean_keep h.2.1 _, clean_keep h.2.2 _⟩
  change (st.vm.setReg r v).getReg f.dst = _
  have eq := h.1
  simp only [Fact.away, Bool.and_eq_true, bne_iff_ne] at hr
  rw [vmState_getReg_setReg_ne _ _ _ _ hr.1, eq]
  cases he : f.val with
  | lit => rfl
  | addr s i =>
    have hs : s ≠ r := by simpa [he] using hr.2
    change _ = (st.vm.setReg r v).getReg s + _
    rw [vmState_getReg_setReg_ne _ _ _ _ hs]; rfl

private theorem holds_gen (h : f.ok = true) (hr : RegsWf st.vm) (pc : Nat) :
    Holds f (st.setReg f.dst (f.val.eval st.vm) pc) := by
  refine ⟨?_, clean_gen _ _, clean_gen _ _⟩
  change (st.vm.setReg _ _).getReg f.dst = _
  simp only [Fact.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : f.dst.toNat < st.vm.regs.size := Nat.lt_of_lt_of_le (by omega : f.dst.toNat < 11) hr
  rw [vmState_getReg_setReg_self _ _ _ hd]
  cases he : f.val with
  | lit => rfl
  | addr s i =>
    have hs : s ≠ f.dst := by
      have h' := h.2
      simp [he] at h'
      exact h'.1
    change _ = (st.vm.setReg _ _).getReg s + _
    rw [vmState_getReg_setReg_ne _ _ _ _ hs]; rfl

private def Continues (out : PackedStepOutcome) (t : PackedIrState) : Prop :=
  out = .cont t ∨ ∃ n sh, out = .contSpan n t sh

private theorem fixed_next {n : Nat} {u : PackedIrState}
    (h : Continues (stepMacroFixed st n u) t) : t = u := by
  unfold Continues stepMacroFixed stepMacroCond at h
  dsimp only at h
  repeat' split at h
  all_goals rcases h with h | ⟨_, _, h⟩ <;> cases h <;> rfl

private theorem holds_same {s : PackedIrState} (hs : Holds f st) (hr : s.vm.regs = st.vm.regs)
    (hw : (s.win0 = st.win0 ∧ s.win1 = st.win1) ∨ (s.win0 = none ∧ s.win1 = none)) :
    Holds f s := by
  refine ⟨?_, ?_⟩
  · have e := hs.1
    cases hv : f.val <;> simp only [hv, Value.eval, VmState.getReg, hr] at e ⊢ <;> exact e
  · rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    · exact hs.2
    · exact ⟨rfl, rfl⟩

private theorem keep_step (hk : keeps f op = true) (hs : Holds f st)
    (h : Continues (stepOpView p sys op st false) t) : Holds f t := by
  have hset : ∀ {d : Reg} {v : UInt64} {pc : Nat} {s : PackedIrState}, f.away d = true →
      s.vm.regs = st.vm.regs → s.win0 = st.win0 → s.win1 = st.win1 →
      Holds f (s.setReg d v pc) := fun hd hr h0 h1 =>
    holds_set (holds_same hs hr (.inl ⟨h0,h1⟩)) hd _ _
  cases op with
  | macroOp k =>
    cases k <;> simp only [keeps, Bool.false_eq_true] at hk <;> try contradiction
    rw [stepOpView, stepMacroOp] at h
    rw [fixed_next h]
    exact hset hk rfl rfl rfl
  | nop =>
    rw [stepOpView] at h
    rw [fixed_next h]
    exact holds_same hs rfl (.inl ⟨rfl,rfl⟩)
  | fusedCmpBranch =>
    simp only [stepOpView] at h
    split at h
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
    split at h
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
    rcases h with h | ⟨_,_,h⟩ <;> cases h
    split
    · exact holds_same (holds_set hs hk _ 0) rfl (.inr ⟨rfl,rfl⟩)
    · exact holds_same hs rfl (.inr ⟨rfl,rfl⟩)
  | _ =>
    all_goals simp only [keeps, Bool.false_eq_true] at hk
    all_goals try contradiction
    all_goals simp only [stepOpView] at h
    all_goals try split at h
    all_goals rcases h with h | ⟨_,_,h⟩ <;> cases h
    all_goals first
      | exact hset hk rfl rfl rfl
      | exact holds_same hs rfl (.inl ⟨rfl,rfl⟩)
      | exact holds_same hs rfl (.inr ⟨rfl,rfl⟩)


private theorem gen_step (hg : gen op = some f) (hf : f.ok = true)
    (hr : RegsWf st.vm) (h : Continues (stepOpView p sys op st false) t) : Holds f t := by
  have gen' : ∀ {s : PackedIrState} {pc : Nat}, s.vm.regs = st.vm.regs →
      Holds f (s.setReg f.dst (f.val.eval s.vm) pc) :=
    fun e => holds_gen hf (by unfold RegsWf; rw [e]; exact hr) _
  unfold gen at hg
  split at hg <;> try contradiction
  all_goals injection hg with eq; subst f
  all_goals simp only [stepOpView, evalAlu64, stepMacroOp] at h
  · rcases h with h | ⟨_,_,h⟩ <;> cases h
    exact gen' rfl
  · rcases h with h | ⟨_,_,h⟩ <;> cases h
    have hz : sext32To64 (Int32.ofUInt32 0) = 0 := rfl
    simp only [Value.eval, hz, UInt64.add_zero] at gen'
    exact gen' rfl
  · rcases h with h | ⟨_,_,h⟩ <;> cases h
    exact gen' rfl
  · rw [fixed_next h]
    exact gen' rfl

private theorem set_self (vm : VmState) (d : Reg) :
    vm.setReg d (vm.getReg d) = vm := by
  suffices (vm.setReg d (vm.getReg d)).regs = vm.regs by
    unfold VmState.setReg at *
    dsimp only at this
    rw [this]
  apply Array.ext
  · exact array_set_bang_size _ _ _
  · intro i hi1 hi2
    rw [← getElem!_pos (vm.setReg d (vm.getReg d)).regs i hi1, ← getElem!_pos vm.regs i hi2]
    by_cases e : d.toNat = i
    · subst i; exact getElem_bang_set_bang_self _ _ _ hi2
    · exact getElem_bang_set_bang_ne _ _ _ _ e

private theorem fixed_one (hc : ¬ st.vm.cu ≤ 0) (u : PackedIrState) :
    stepMacroFixed st 1 u = .cont u := by
  have hgt : ¬ st.vm.cu.toInt ≤ 0 := fun h => hc (Int64.le_iff_toInt_le.mpr h)
  have hge : ¬ st.vm.cu.toInt < ((1 : Nat) : Int) := by omega
  simp only [stepMacroFixed, stepMacroCond, show Nat.max 1 1 = 1 from rfl,
    hge, Nat.le_refl, ↓reduceIte]

open Trjitt.Tactics.FrameSpec X64EmitOps

/-- Even when the caller requests both reloads, the unit divisor selects
    the identity plan, with neither scratch register clobbered. -/
theorem wide_zero_bytes (b : CodeBuf) (ct ca d : UInt8) (spill0 spill1 : Bool) :
    emitX64MacroStraightLineToBuf b .constUdiv64 ct ca d 0 0 0 0 1 spill0 spill1 = b := by
  unfold emitX64MacroStraightLineToBuf emitX64MacroStraightLine
  dsimp only
  split <;> rfl

private theorem unit_div (v : UInt64) : v / 1 = v := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div]
  exact Nat.div_one _

private theorem wide_step (d sp ct ca : UInt8) :
    stepOpView p sys (.macroOp .constUdiv64 sp ct ca d 0 0 0 0 1) st false =
      stepOpView p sys (.macroOp .leaImm64 sp ct ca d d 0 0 0 0) st false := by
  have hz : sext32To64 (Int32.ofUInt32 0) = 0 := rfl
  have ho : sext32To64 (Int32.ofUInt32 1) = 1 := rfl
  simp only [stepOpView, stepMacroOp, hz, ho, UInt64.add_zero,
    show ((0 : UInt32) >>> 1 &&& 1 == 1) = false from rfl,
    show ((0 : UInt32) &&& 1 == 1) = false from rfl,
    show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, unit_div]

private theorem rewrite_step (hg : gen op = some f) (hs : Holds f st)
    (hc : ¬ st.vm.cu ≤ 0) (hhot : st.coldMidBlock = false) :
    stepOpView p sys (replacement op) st false = stepOpView p sys op st false := by
  have same : ∀ {v : VmState}, v.regs = st.vm.regs →
      v.setReg f.dst (f.val.eval v) = v := by
    intro v hv
    have eq := hs.1
    have h : v.getReg f.dst = f.val.eval v := by
      cases he : f.val <;> simp only [he, Value.eval, VmState.getReg, hv] at eq ⊢ <;> exact eq
    rw [← h, set_self]
  have w0 := hs.2.1
  have w1 := hs.2.2
  unfold Clean at w0 w1
  have hz : sext32To64 (Int32.ofUInt32 0) = 0 := rfl
  have one : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
  have price : decodeMacroCu 1 = 1 := rfl
  unfold gen at hg
  split at hg <;> try contradiction
  all_goals injection hg with eq; subst f
  all_goals simp only [Value.eval, hz, UInt64.add_zero] at same
  all_goals
    simp only [replacement, wide_step]
    simp only [stepOpView, stepMacroOp, IrOpView.slotSpan, evalAlu64,
      one, price, fixed_one hc, PackedIrState.setReg, Bool.false_and, hhot, w0, w1,
      hz, UInt64.add_zero, show Int64.ofInt (1 : Nat) = 1 from rfl]
  · rw [same (v := {st.vm with cu := st.vm.cu - 1}) rfl]
  · rw [same (v := {st.vm with cu := st.vm.cu - 1}) rfl]
  · rw [same (v := {st.vm with cu := st.vm.cu - 1}) rfl]
    rename_i d _
    have e := set_self {st.vm with cu := st.vm.cu - 1} d
    change VmState.setReg _ d (st.vm.getReg d) = _ at e
    rw [e]; rfl
  · rename_i d s _ _ off _
    let v := {st.vm with cu := st.vm.cu - Int64.ofInt (decodeMacroCu 2)}
    have e := set_self v d
    change v.setReg d (st.vm.getReg d) = v at e
    have e' := same (v := v) rfl
    change v.setReg d (st.vm.getReg s + sext32To64 (Int32.ofUInt32 off)) = v at e'
    rw [e, e']

private def Barrier (a : Analysis) (pc : Nat) : Prop :=
  pc < a.p.numSlots → a.flow.inDegOf pc ≥ 3

private structure Inv (a : Analysis) (st : PackedIrState) : Prop where
  regs : RegsWf st.vm
  cold : st.coldMidBlock = true → a.flow.hasCallReg = true
  frames : ∀ fr ∈ st.vm.frames, Barrier a fr.returnPc
  live : st.coldMidBlock = false → dead a st.vm.pc = false
  facts : st.coldMidBlock = false → ∀ (f : Fact) (s : List Nat), f.ok = true →
    (∀ x ∈ s, Closed a f s x) → st.vm.pc ∈ s → Holds f st

private theorem blocked (hb : Barrier a x) (ho : openAt a x = true) : False := by
  simp only [openAt, Bool.and_eq_true, decide_eq_true_eq] at ho
  exact Nat.not_lt_of_ge (UInt8.le_iff_toNat_le.mp (hb ho.1.1.1.1.1.1))
    (UInt8.lt_iff_toNat_lt.mp ho.1.1.1.1.1.2)

private theorem live_barrier (hb : Barrier a x) : dead a x = false := by
  simp [dead, Bool.eq_false_iff.mpr (blocked hb)]

private theorem landing (hcr : a.flow.hasCallReg = true) (hl : a.p.isLeader x = true)
    (ho : openAt a x = true) : False := by
  simp [openAt, hcr, hl] at ho

private theorem live_landing (hcr : a.flow.hasCallReg = true) (hl : a.p.isLeader x = true) :
    dead a x = false := by
  simp [dead, Bool.eq_false_iff.mpr (landing hcr hl)]

private theorem push_barrier {fr : CallFrame} {fs : Array CallFrame}
    (h : ∀ u ∈ fs, Barrier a u.returnPc) (hb : Barrier a fr.returnPc) :
    ∀ u ∈ fs.push fr, Barrier a u.returnPc := by
  intro u hu
  rcases Array.mem_push.mp hu with hu | rfl
  · exact h u hu
  · exact hb

private theorem pop_barrier {fs : Array CallFrame} (h : ∀ u ∈ fs, Barrier a u.returnPc) :
    ∀ u ∈ fs.pop, Barrier a u.returnPc := by
  intro u hu
  rw [← Array.mem_toList_iff, Array.toList_pop] at hu
  exact h u (Array.mem_toList_iff.mp (List.dropLast_subset _ hu))

private theorem step_regs (hsys : SyscallPcWf sys) (hr : RegsWf st.vm) {c : Bool}
    (h : Continues (stepOpView p sys op st c) t) : RegsWf t.vm := by
  have e := stepOpView_preserves_regsWf p sys hsys op (st := st) (st' := t) c hr
  rcases h with h | ⟨n, sh, h⟩
  · exact e.1 h
  · exact e.2 n sh h

private theorem hot_next (hsys : SyscallPcWf sys) (hs : Inv a st) (hot : st.coldMidBlock = false)
    (hq : st.vm.pc < a.p.numSlots)
    (h : Continues (stepOpView a.p sys (a.p.getSlot st.vm.pc) st false) t) : Inv a t := by
  have hr := step_regs hsys hs.regs h
  by_cases hi : ∃ tgt, a.p.getSlot st.vm.pc = .callImm tgt
  · obtain ⟨tgt, he⟩ := hi
    have hb := a.sound.callImmBarr _ hq tgt he
    rw [he] at h
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and] at h
    repeat' split at h
    all_goals rcases h with h | ⟨_,_,h⟩ <;> cases h
    exact ⟨hr, fun h => (by cases h), push_barrier hs.frames hb.2, fun _ => live_barrier hb.1,
      fun _ _ _ _ hc hm => False.elim (blocked hb.1 (hc _ hm).1)⟩
  by_cases hj : ∃ r, a.p.getSlot st.vm.pc = .callReg r
  · obtain ⟨r, he⟩ := hj
    have hb := a.sound.callRegBarr _ hq r he
    have hcr : a.flow.hasCallReg = true := by
      cases e : a.flow.hasCallReg
      · exact absurd he (a.sound.noCallReg e _ hq r)
      · rfl
    rw [he] at h
    simp only [stepOpView, IrOpView.slotSpan] at h
    repeat' split at h
    all_goals rcases h with h | ⟨_,_,h⟩ <;> cases h
    refine ⟨hr, fun _ => hcr, push_barrier hs.frames hb, ?_, ?_⟩
    · exact fun hot => live_landing hcr (by simpa [PackedIrState.clearWins] using hot)
    intro hhot _ _ _ hc hm
    exact False.elim (landing hcr (by simpa [PackedIrState.clearWins] using hhot) (hc _ hm).1)
  by_cases hk : ∃ i, a.p.getSlot st.vm.pc = .callSyscall i
  · obtain ⟨i, he⟩ := hk
    have hb := a.sound.callSysBarr _ hq i he
    rw [he] at h
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and] at h
    split at h
    · rename_i v hv
      have hw := hsys i {st.vm with cu := st.vm.cu-1, pc := st.vm.pc+1} v hs.regs hv
      rcases h with h | ⟨_,_,h⟩ <;> cases h
      refine ⟨hr, fun h => (by cases h), ?_, ?_, ?_⟩
      · simp only [PackedIrState.clearWins, hw.2.2]; exact hs.frames
      · simp only [PackedIrState.clearWins, hw.2.1]; exact fun _ => live_barrier hb
      · intro _ _ _ _ hc hm
        simp only [PackedIrState.clearWins, hw.2.1] at hm
        exact False.elim (blocked hb (hc _ hm).1)
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
  by_cases hx : a.p.getSlot st.vm.pc = .exit
  · rw [hx] at h
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · rename_i hp
      have hm : st.vm.frames.back! ∈ st.vm.frames := by
        unfold Array.back!
        rw [getElem!_pos _ _ (by omega)]
        exact Array.getElem_mem _
      rcases h with h | ⟨_,_,h⟩ <;> cases h
      exact ⟨hr, fun h => (by cases h), pop_barrier hs.frames,
        fun _ => live_barrier (hs.frames _ hm), fun _ _ _ _ hc m => False.elim (blocked (hs.frames _ hm) (hc _ m).1)⟩
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
  simp only [not_exists] at hi hj hk
  have he := stepOpView_hasFlowEdge a.p sys st t st.vm.pc rfl hi hk hj hx
  have hf := stepOpView_nonCall_preserves_frames_and_cold a.p sys _ (st' := t) hot hi hk hj hx
  have both : HasFlowEdge a.p st.vm.pc t.vm.pc ∧ t.coldMidBlock = false ∧ t.vm.frames = st.vm.frames := by
    rcases h with h | ⟨n, sh, h⟩
    · exact ⟨he.1 h, hf.1 h⟩
    · exact ⟨he.2 n sh h, hf.2 n sh h⟩
  refine ⟨hr, fun h => (by rw [both.2.1] at h; cases h), (by rw [both.2.2]; exact hs.frames), ?_, ?_⟩
  · intro _
    unfold dead
    cases ho : openAt a t.vm.pc
    · rfl
    simp only [openAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    have hpos := a.sound.edgePos _ hq _ ho.1.1.1.1.1.1 both.1
    have hn : a.flow.inDegOf t.vm.pc ≠ 0 := by intro e; rw [e] at hpos; contradiction
    simp [hn]
  intro _ f s ok hc hm
  by_cases hg : gen (a.p.getSlot st.vm.pc) = some f
  · exact gen_step hg ok hs.regs h
  have hq' := incoming_complete (hc _ hm).1 hq both.1
  have hn : st.vm.pc ∈ need a f t.vm.pc := List.mem_filter.mpr ⟨hq', by simp [hs.live hot, readSlot, hg]⟩
  have hp := (hc _ hm).2 _ hn
  exact keep_step hp.1 (hs.facts hot _ s ok hc hp.2) h

-- The following two raw instruction lemmas follow FusedPipeline's cold simulation.
-- Raw calls can install a return address even when no packed call exists there.

private theorem raw_opcode (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem raw_frames (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩


private theorem cold_next (hsys : SyscallPcWf sys) (hs : Inv a st)
    (cold : st.coldMidBlock = true) (hq : st.vm.pc < a.p.numSlots) {insn : Insn}
    (hd : decodeAtWithMode a.p.version a.p.rawText st.vm.pc a.p.version.staticSyscalls = .ok insn)
    (h : Continues (stepOpView a.p sys (.ofInsn insn) st true) t) : Inv a t := by
  have hr := step_regs hsys hs.regs h
  have hc := raw_frames a.p sys hsys insn (st' := t) hs.regs
  rcases h with h | ⟨n, sh, h⟩
  case inr => exact False.elim (hc.2 n sh h)
  obtain ⟨e, frames⟩ := hc.1 h
  refine ⟨hr, fun _ => hs.cold cold, ?_, ?_, ?_⟩
  · rcases frames with h | ⟨_,h⟩ | ⟨call, fr, ret, h⟩ <;> rw [h]
    · exact hs.frames
    · exact pop_barrier hs.frames
    · apply push_barrier hs.frames
      rw [ret]
      apply a.sound.rawCallBarr _ hq
      have r := raw_opcode _ _ _ _ _ hd call
      simp only [rawTextIsCallOpcode, r.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
      exact r.2
  · intro hot
    rw [hot] at e
    exact live_landing (hs.cold cold) (by simpa using e.symm)
  · intro hot _ _ _ cl m
    rw [hot] at e
    exact False.elim (landing (hs.cold cold) (by simpa using e.symm) (cl _ m).1)

private theorem enter_hot (hs : Inv a st)
    (h : ¬ (st.coldMidBlock && !a.p.isLeader st.vm.pc) = true) :
    Inv a {st with coldMidBlock := false} := by
  refine ⟨hs.regs, fun h => (by cases h), hs.frames, ?_, ?_⟩
  · intro _
    cases e : st.coldMidBlock with
    | false => exact hs.live e
    | true => exact live_landing (hs.cold e) (by simpa [e] using h)
  intro _ f s ok cl m
  cases e : st.coldMidBlock with
  | false => exact hs.facts e f s ok cl m
  | true => exact False.elim (landing (hs.cold e) (by simpa [e] using h) (cl _ m).1)

private theorem eligible_facts (hs : Inv a st) (hot : st.coldMidBlock = false)
    (h : eligible a st.vm.pc = true) :
    ∃ f, gen (a.p.getSlot st.vm.pc) = some f ∧ Holds f st := by
  unfold eligible readSlot at h
  split at h
  · contradiction
  · rename_i f hg
    simp only [Bool.and_eq_true] at h
    obtain ⟨s, -, ht, hc⟩ := trace_closed h.2
    exact ⟨f, hg, hs.facts hot f s h.1.1 (fun x m => hc x m (by simp)) (ht _ (by simp))⟩

private structure Rewritten (a : Analysis) (p' : PackedIrProg) : Prop where
  hdr : ProgHeaderEq p' a.p
  slots : ∀ x, p'.getSlot x = a.p.getSlot x ∨
    (eligible a x = true ∧ p'.getSlot x = replacement (a.p.getSlot x))

private theorem Rewritten.empty (h : Rewritten a p') (x : Nat) :
    (p'.getSlot x == .empty) = (a.p.getSlot x == .empty) := by
  rcases h.slots x with e | ⟨ok, e⟩
  · rw [e]
  rw [e]
  unfold eligible readSlot at ok
  split at ok
  · contradiction
  · rename_i f hg
    unfold gen at hg
    split at hg <;> first | contradiction | (rename_i eq; rw [eq]; rfl)

private theorem Rewritten.tail (h : Rewritten a p') (hx : isMacro (a.p.getSlot x) = true) :
    p'.getSlot (x+1) = a.p.getSlot (x+1) ∧ p'.getSlot (x+3) = a.p.getSlot (x+3) := by
  constructor
  all_goals
    apply Or.resolve_right (h.slots _)
    rintro ⟨ok, -⟩
    simp [eligible, protectedSlot, readSlot, hx] at ok
    split at ok <;> simp_all

private theorem sim_self {out : PackedStepOutcome}
    (h : ∀ t, Continues out t → Inv a t) :
    StepOutcomeRel (fun s t => s = t ∧ Inv a t) out out := by
  cases out with
  | halt => exact ⟨rfl,rfl⟩
  | haltSpan => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | cont => exact ⟨rfl, h _ (.inl rfl)⟩
  | contSpan => exact ⟨rfl, ⟨rfl, h _ (.inr ⟨_,_,rfl⟩)⟩, fun _ => rfl⟩

private theorem simulate (h : Rewritten a p') (hsys : SyscallPcWf sys) (hs : Inv a st) :
    StepOutcomeRel (fun s t => s = t ∧ Inv a t)
      (stepPackedIr p' sys st) (stepPackedIr a.p sys st) := by
  unfold stepPackedIr
  rw [h.hdr.numSlots_eq, h.hdr.isLeader_eq, h.empty, h.hdr.version_eq, h.hdr.rawText_eq]
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  rename_i hcu hpc
  have hq : st.vm.pc < a.p.numSlots := by omega
  split
  · rename_i hc
    split
    · exact ⟨rfl,rfl⟩
    split
    · rename_i i hd
      rw [stepOpView_congr_prog p' a.p sys _ st true h.hdr h.empty (by
        rintro ⟨_,_,_,_,_,_,_,_,_,_,e⟩
        cases i <;> cases e)]
      exact sim_self fun _ he => cold_next hsys hs (by simp_all only [Bool.and_eq_true]) hq hd he
    · exact ⟨rfl,rfl⟩
  · rename_i hc
    let u := {st with coldMidBlock := false}
    have hu := enter_hot hs hc
    have e : stepOpView p' sys (p'.getSlot st.vm.pc) u false =
        stepOpView a.p sys (a.p.getSlot st.vm.pc) u false := by
      have eg := stepOpView_congr_prog p' a.p sys (a.p.getSlot st.vm.pc) u false h.hdr h.empty (by
        rintro ⟨_,_,_,_,_,_,_,_,_,_,hm⟩
        exact h.tail (x := st.vm.pc) (by rw [hm]; rfl))
      rcases h.slots st.vm.pc with eq | ⟨ok, eq⟩
      · rw [eq, eg]
      obtain ⟨_, hg, hf⟩ := eligible_facts hu rfl ok
      rw [eq, ← eg]
      exact rewrite_step hg hf hcu rfl
    rw [e]
    exact sim_self fun _ he => hot_next hsys hu rfl hq he


private theorem replacement_wf (op : IrOpView) (h : gen op = some f) :
    (replacement op).WellFormed := by
  unfold gen at h
  split at h <;> try contradiction
  · trivial
  · trivial
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

private def applySites (a : Analysis) : List Nat → PackedIrProg → PackedIrProg
  | [], out => out
  | x::rest, out =>
    if 16*x+16 ≤ out.slots.size ∧ eligible a x = true then
      applySites a rest (out.setSlot x (replacement (readSlot a.p x)))
    else applySites a rest out

private theorem applySites_ok (xs : List Nat) (h : Rewritten a p') :
    Rewritten a (applySites a xs p') := by
  induction xs generalizing p' with
  | nil => exact h
  | cons x xs ih =>
    rw [applySites]
    split
    · rename_i hx
      apply ih
      refine ⟨h.hdr.setSlot _ _, ?_⟩
      intro y
      by_cases e : x = y
      · subst y
        refine .inr ⟨hx.2, PackedIrProg.getSlot_setSlot_self _ _ _ hx.1 ?_⟩
        have ok := hx.2
        unfold eligible readSlot at ok
        split at ok
        · contradiction
        · rename_i f hg
          exact replacement_wf _ hg
      · rw [PackedIrProg.getSlot_setSlot_ne _ _ _ _ e]
        exact h.slots y
    · exact ih h

def optimize (p : PackedIrProg) : PackedIrProg :=
  if h : p.numSlots < 2^32 then
    match candidates p (graph p) with
    | [] => p
    | x::xs => applySites (analyze p h) (x::xs) p
  else p

private theorem unchanged (a : Analysis) : Rewritten a a.p :=
  ⟨.refl _, fun _ => .inl rfl⟩

private theorem optimized (h : p.numSlots < 2^32) :
    Rewritten (analyze p h) (optimize p) := by
  unfold optimize
  rw [dite_eq_left h]
  split
  · exact unchanged _
  · exact applySites_ok _ (unchanged _)

theorem header (p : PackedIrProg) : ProgHeaderEq (optimize p) p := by
  by_cases h : p.numSlots < 2^32
  · exact (optimized h).hdr
  · rw [optimize, dite_eq_right h]; exact .refl _

private theorem sound (h : Rewritten a p') (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState)
    (he : EntryState a.p vm) :
    OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm)
      (packedSemantics.runFuel a.p sys fuel vm) := by
  apply runFuel_obsEq_of_stepRel (fun s t => s = t ∧ Inv a t)
    (fun _ _ h => congrArg PackedIrState.vm h.1)
  · rintro _ _ ⟨rfl, hs⟩
    exact simulate h hsys hs
  · refine ⟨rfl, he.regsWf, fun h => (by cases h), ?_, ?_, ?_⟩
    · simp [he.frames]
    · intro _; apply live_barrier; dsimp only; rw [he.pc]; exact a.sound.entryBarr
    · intro _ _ _ _ cl m
      have hb : Barrier a vm.pc := by rw [he.pc]; exact a.sound.entryBarr
      exact False.elim (blocked hb (cl _ m).1)

/-- Only redundant definitions are changed. Native clients also need
this slot relation to transport operand and instruction-boundary proofs. -/
theorem slots (p : PackedIrProg) (x : Nat) :
    (optimize p).getSlot x = p.getSlot x ∨
      ((∃ f, gen (p.getSlot x) = some f) ∧
        (optimize p).getSlot x = replacement (p.getSlot x)) := by
  by_cases h : p.numSlots < 2^32
  · rcases (optimized h).slots x with e | ⟨ok, e⟩
    · exact .inl e
    refine .inr ⟨?_, e⟩
    unfold eligible readSlot at ok
    split at ok
    · contradiction
    · rename_i f hg
      exact ⟨f, hg⟩
  · rw [optimize, dite_eq_right h]
    exact .inl rfl

end Proof

#trjitt_verify_axioms slots

def loopLicmPass : VerifiedPackedPass packedSemantics.runFuel where
  name := "loopLicm"
  run := optimize
  entryPc_eq p := (header p).entryPc_eq
  wf p := (header p).wf
  sound p sys hs fuel vm he := by
    by_cases h : p.numSlots < 2^32
    · exact sound (optimized h) hs fuel vm he
    · rw [optimize, dite_eq_right h]; exact OutcomeObsEq.refl _

#trjitt_verify_axioms incoming_complete
#trjitt_verify_axioms trace_closed
#trjitt_verify_axioms wide_zero_bytes
#trjitt_verify_axioms rewrite_step
#trjitt_verify_axioms simulate
#trjitt_verify_axioms header
#trjitt_verify_axioms loopLicmPass

end Trjitt.Ir.LoopLicm

