import Trjitt.Backend.MachPlan

/-! Conditional fallthroughs between read-only slices. A cold replay rejoins
    at the original branch. Only a successful parent uses the second copy
    of the branch leading to a metered child body. -/
namespace Trjitt.Backend.WindowEdges

open Trjitt.Ir Trjitt.Sbpf

def covers (a b : WindowGuardPlan) : Bool :=
  a.winSlot == b.winSlot && a.baseReg == b.baseReg && a.minOff == b.minOff &&
  a.writable == b.writable && b.span ≤ a.span

def coversSlice : SliceKind → SliceKind → Bool
  | .guarded1 a, .guarded1 b => covers a b
  | .guarded2 a c, .guarded2 b d =>
    (covers a b && covers c d) || (covers a d && covers c b)
  | _, _ => false

def widen (a b : WindowGuardPlan) : WindowGuardPlan :=
  { a with span := max a.span b.span }

def candidate : SliceKind → SliceKind → SliceKind
  | .guarded1 a, .guarded1 b => .guarded1 (widen a b)
  | .guarded2 a c, .guarded2 b d =>
    -- Slice order is first use order. Each pointer stays in its own slot.
    .guarded2 (widen a (if a.winSlot == b.winSlot then b else d))
      (widen c (if a.winSlot == b.winSlot then d else b))
  | _, _ => .plain

/-- The default matches the 256-byte bound for a local run. Keep the bound
    explicit for the span proofs and below the Arm immediate limit. -/
def small (a : WindowGuardPlan) (limit : UInt32 := 256) : Bool :=
  !a.clobbersHostReg && !a.writable && a.baseReg.toNat < 11 && a.span > 0 && a.span ≤ limit

def eligible : SliceKind → Bool
  | .guarded1 a => small a
  | .guarded2 a b => small a && small b && a.winSlot != b.winSlot
  | _ => false

def preservesBase (k : SliceKind) (dst : Reg) : Bool :=
  match k with
  | .guarded1 a => dst != a.baseReg
  | .guarded2 a b => dst != a.baseReg && dst != b.baseReg
  | _ => false

/-- Restrict the live range to single-slot native loads. No writes to either
    base, memory changes, helper calls, spill reloads or extra guards. -/
def cleanLoads (ir : PackedIrProg) (k : SliceKind) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 =>
    match ir.getSlot pc with
    | .fastWinLoad _ _ dst .. => dst.toNat < 10 && preservesBase k dst && cleanLoads ir k (pc+1) n
    | _ => false

def firstKind (b : MachBlock) := if b.slices.isEmpty then SliceKind.plain else b.slices[0]!.kind

def isConditional : IrOpView → Bool
  | .jcc64Reg .. | .jcc64Imm .. | .jcc32Reg .. | .jcc32Imm .. => true
  | _ => false

def edge? (ir : PackedIrProg) (parent child : MachBlock) (req : SliceKind) : Option SliceKind := do
  guard (parent.endPc == child.startPc && parent.slices.size == 2 && !child.slices.isEmpty)
  let a := parent.slices[0]!
  let t := parent.slices[1]!
  let b := child.slices[0]!
  guard (a.startPc == parent.startPc && a.endPc == t.startPc && t.kind == .plain &&
    t.endPc == parent.endPc && t.startPc.toNat + 1 == t.endPc.toNat &&
    isConditional (ir.getSlot t.startPc.toNat) && b.startPc == child.startPc &&
    eligible a.kind && eligible b.kind && eligible req)
  let k := candidate a.kind req
  guard (eligible k && coversSlice k a.kind && coversSlice k req &&
    cleanLoads ir k a.startPc.toNat (a.endPc.toNat - a.startPc.toNat) &&
    cleanLoads ir req b.startPc.toNat (b.endPc.toNat - b.startPc.toNat))
  return k

structure Entry where
  kind : SliceKind
  reuseNext : Bool
  deriving Inhabited

/-- Right-to-left so an incoming edge covers all subsequent widened checks. -/
private def fill (ir : PackedIrProg) (blocks : Array MachBlock) : Nat → Array Entry → Array Entry
  | 0, out => out
  | i+1, out =>
    let next := if i+1 < blocks.size then
      edge? ir blocks[i]! blocks[i+1]! out[i+1]!.kind else none
    let entry : Entry := ⟨next.getD (firstKind blocks[i]!), next.isSome⟩
    fill ir blocks i (out.set! i entry)

def plan (ir : PackedIrProg) (blocks : Array MachBlock) : Array Entry :=
  fill ir blocks blocks.size (Array.replicate blocks.size default)

private theorem stable (ir : PackedIrProg) (bs : Array MachBlock) :
    ∀ n out i, n ≤ i → (fill ir bs n out)[i]! = out[i]! := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro out i hi
    rw [fill, ih _ i (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]

/-- Certificate for the exact entries consumed by both native layout loops. -/
theorem plan_reuse (ir : PackedIrProg) (bs : Array MachBlock) (i : Nat) (hi : i < bs.size)
    (reuse : (plan ir bs)[i]!.reuseNext = true) :
    i+1 < bs.size ∧ edge? ir bs[i]! bs[i+1]! (plan ir bs)[i+1]!.kind =
      some (plan ir bs)[i]!.kind := by
  suffices ∀ n (out : Array Entry), out.size = bs.size → i < n →
      (fill ir bs n out)[i]!.reuseNext = true →
      i+1 < bs.size ∧ edge? ir bs[i]! bs[i+1]! (fill ir bs n out)[i+1]!.kind =
        some (fill ir bs n out)[i]!.kind from
    this bs.size _ (Array.size_replicate ..) hi reuse
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro out sz h
    rw [fill]
    by_cases eq : i = n
    · subst n
      rw [stable ir bs _ _ i (by omega), stable ir bs _ _ (i+1) (by omega),
        getElem_bang_set_bang_self _ _ _ (by omega),
        getElem_bang_set_bang_ne _ _ _ _ (by omega)]
      split
      · rename_i hn
        cases edge? ir bs[i]! bs[i+1]! out[i+1]!.kind <;> simp [hn]
      · simp
    · apply ih _ _ (by omega)
      simp [Array.set!_eq_setIfInBounds,sz]

#trjitt_verify_axioms stable
#trjitt_verify_axioms plan_reuse

theorem edge_coverage {ir : PackedIrProg} {p c : MachBlock} {req k : SliceKind}
    (h : edge? ir p c req = some k) :
    p.endPc = c.startPc ∧ coversSlice k p.slices[0]!.kind = true ∧ coversSlice k req = true ∧
    cleanLoads ir k p.slices[0]!.startPc.toNat
      (p.slices[0]!.endPc.toNat - p.slices[0]!.startPc.toNat) = true ∧
    isConditional (ir.getSlot p.slices[1]!.startPc.toNat) = true := by
  simp only [edge?, guard, pure, bind, Option.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at *
  rename_i h₁ h₂ h₃
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  split at h₃ <;> try cases h₃
  grind

#trjitt_verify_axioms edge_coverage

theorem kind_plain {k : SliceKind} (h : (k == SliceKind.plain) = true) : k = .plain := by
  cases k <;> first | rfl | (exact absurd h (by simp [BEq.beq, instBEqSliceKind.beq]))

/-- **What an edge says of the two blocks.** The parent is its checked loads and a conditional branch, the child starts with checked loads, and the checks `k` of the parent
    cover those the child asks for, `req`. -/
structure Edge (ir : PackedIrProg) (p c : MachBlock) (req k : SliceKind) : Prop where
  next   : p.endPc = c.startPc
  two    : p.slices.size = 2
  some   : c.slices.isEmpty = false
  opens  : p.slices[0]!.startPc = p.startPc
  meets  : p.slices[0]!.endPc = p.slices[1]!.startPc
  plain  : p.slices[1]!.kind = .plain
  ends   : p.slices[1]!.endPc = p.endPc
  one    : p.slices[1]!.startPc.toNat + 1 = p.slices[1]!.endPc.toNat
  branch : isConditional (ir.getSlot p.slices[1]!.startPc.toNat) = true
  starts : c.slices[0]!.startPc = c.startPc
  ok     : eligible k = true
  okReq  : eligible req = true
  covers : coversSlice k p.slices[0]!.kind = true
  asks   : coversSlice k req = true
  loads  : cleanLoads ir k p.slices[0]!.startPc.toNat (p.slices[0]!.endPc.toNat - p.slices[0]!.startPc.toNat) = true
  loads' : cleanLoads ir req c.slices[0]!.startPc.toNat (c.slices[0]!.endPc.toNat - c.slices[0]!.startPc.toNat) = true

theorem of_guard {c : Prop} [Decidable c] {α : Type} {f : Unit → Option α} {a : α} (h : (guard c >>= f) = some a) : c ∧ f () = some a := by
  by_cases hc : c
  · exact ⟨hc, by simpa [guard, hc] using h⟩
  · simp only [guard, hc, ↓reduceIte] at h
    exact nomatch (show (none : Option α) = some a from h)

theorem edge_spec {ir : PackedIrProg} {p c : MachBlock} {req k : SliceKind} (h : edge? ir p c req = some k) : Edge ir p c req k := by
  unfold edge? at h
  obtain ⟨a1, h⟩ := of_guard h
  obtain ⟨a2, h⟩ := of_guard h
  obtain ⟨a3, h⟩ := of_guard h
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at a1 a2 a3
  exact ⟨a1.1.1, a1.1.2, a1.2, a2.1.1.1.1.1.1.1.1.1, a2.1.1.1.1.1.1.1.1.2, kind_plain a2.1.1.1.1.1.1.1.2, a2.1.1.1.1.1.1.2, a2.1.1.1.1.1.2, a2.1.1.1.1.2,
    a2.1.1.1.2, a3.1.1.1.1, a2.2, a3.1.1.1.2, a3.1.1.2, a3.1.2, a3.2⟩

#trjitt_verify_axioms edge_spec

end Trjitt.Backend.WindowEdges
