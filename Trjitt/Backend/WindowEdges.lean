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
  | .guarded2 a c, .guarded2 b d => covers a b && covers c d
  | _, _ => false

def widen (a b : WindowGuardPlan) : WindowGuardPlan :=
  { a with span := max a.span b.span }

def candidate : SliceKind → SliceKind → SliceKind
  | .guarded1 a, .guarded1 b => .guarded1 (widen a b)
  | .guarded2 a c, .guarded2 b d => .guarded2 (widen a b) (widen c d)
  | _, _ => .plain

def small (a : WindowGuardPlan) : Bool :=
  !a.clobbersHostReg && !a.writable && a.baseReg.toNat < 11 && a.span > 0 && a.span ≤ 128

def eligible : SliceKind → Bool
  | .guarded1 a => small a
  | .guarded2 a b => small a && small b && a.winSlot != b.winSlot
  | _ => false

def preservesBase (k : SliceKind) (dst : Reg) : Bool :=
  match k with
  | .guarded1 a => dst != a.baseReg
  | .guarded2 a b => dst != a.baseReg && dst != b.baseReg
  | _ => false

/-- Non-trapping 64-bit immediate ALU ops that preserve both `rdx` (`win0`) and `rcx` (`win1`)
    on x86-64 (and all window registers on ARM64). Excludes `div`/`mod`/`sdiv`/`smod` and
    `uhmul`/`shmul`. -/
def cleanAlu64Imm : AluOp → Bool
  | .add | .sub | .mul | .or | .and | .lsh | .rsh | .neg | .xor | .mov | .arsh | .hor64 => true
  | _ => false

/-- Non-trapping 32-bit immediate ALU ops that preserve both `rdx` (`win0`) and `rcx` (`win1`). -/
def cleanAlu32Imm : AluOp → Bool
  | .add | .sub | .mul | .or | .and | .lsh | .rsh | .neg | .xor | .mov | .arsh => true
  | _ => false

/-- Non-trapping register-register ALU ops (64- or 32-bit) that preserve both `rdx` and `rcx`
    (excludes `div`/`mod`/`sdiv`/`smod`, `uhmul`/`shmul`, `hor64`, and variable `CL`-shifts
    `lsh`/`rsh`/`arsh`). -/
def cleanAluReg : AluOp → Bool
  | .add | .sub | .mul | .or | .and | .neg | .xor | .mov => true
  | _ => false

/-- Single-slot IR ops that preserve every checked window in `k` across both x86-64 and ARM64:
    stride 1, no clobber of `rdx`/`rcx` (x64) or `xWin0`/`xWin1` (ARM64), no write to any
    guard's base register, no memory layout change, and no window access other than
    `.fastWinLoad`. -/
def cleanSlot (k : SliceKind) : IrOpView → Bool
  | .fastWinLoad _ _ dst .. => dst.toNat < 10 && preservesBase k dst
  | .fastFrameLoad _ dst _ => dst.toNat < 10 && preservesBase k dst
  | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .nop _ => true
  | .alu64Imm op dst _ => cleanAlu64Imm op && dst.toNat < 10 && preservesBase k dst
  | .alu64Reg op dst _ => cleanAluReg op && dst.toNat < 10 && preservesBase k dst
  | .alu32Imm op dst _ => cleanAlu32Imm op && dst.toNat < 10 && preservesBase k dst
  | .alu32Reg op dst _ => cleanAluReg op && dst.toNat < 10 && preservesBase k dst
  | .endian _ dst => dst.toNat < 10 && preservesBase k dst
  | _ => false

/-- Restrict the live range to single-slot window-preserving ops: checked loads, frame accesses,
    non-clobbering ALU/endian ops, and nops. No writes to either base, no host window-register
    clobbers (`rdx`/`rcx` on x64; `xWin0`/`xWin1` on ARM64), no memory layout changes, helper
    calls, extra guards, or multi-slot ops. -/
def cleanLoads (ir : PackedIrProg) (k : SliceKind) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 => cleanSlot k (ir.getSlot pc) && cleanLoads ir k (pc+1) n

theorem cleanLoads_at {ir : PackedIrProg} {k : SliceKind} :
    ∀ {n pc : Nat}, cleanLoads ir k pc n = true → ∀ q, pc ≤ q → q < pc + n →
      cleanSlot k (ir.getSlot q) = true
  | 0, _, _ => fun _ h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    rw [cleanLoads, Bool.and_eq_true] at h
    by_cases e : q = pc
    · rw [e]; exact h.1
    · exact cleanLoads_at h.2 q (by omega) (by omega)

theorem cleanSlot_stride {k : SliceKind} {op : IrOpView} (h : cleanSlot k op = true) :
    op.slotStride = 1 := by
  cases op <;> simp only [cleanSlot, Bool.false_eq_true] at h <;> rfl

#trjitt_verify_axioms cleanLoads_at
#trjitt_verify_axioms cleanSlot_stride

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

/-! ## Concrete non-vacuous witnesses for mixed guarded slices -/

section Witness

private def witnessGuard (span : UInt32) : WindowGuardPlan :=
  { winSlot := 0, writable := false, baseReg := 1, minOff := 0, span := span,
    clobbersHostReg := false, coldDeoptSliceId := 0 }

private def witnessParent : MachBlock :=
  { blockId := 0, startPc := 0, endPc := 8, blockMaxCu := 8, liveIn := 0, liveOut := 0
    slices := #[
      { startPc := 0, endPc := 7, cuConsumedBefore := 0, sliceCu := 7,
        kind := .guarded1 (witnessGuard 8) },
      { startPc := 7, endPc := 8, cuConsumedBefore := 7, sliceCu := 1,
        kind := .plain }
    ] }

private def witnessChild : MachBlock :=
  { blockId := 1, startPc := 8, endPc := 11, blockMaxCu := 3, liveIn := 0, liveOut := 0
    slices := #[
      { startPc := 8, endPc := 11, cuConsumedBefore := 0, sliceCu := 3,
        kind := .guarded1 (witnessGuard 24) }
    ] }

private theorem witnessParent_s0 : witnessParent.slices[0]! =
    { startPc := 0, endPc := 7, cuConsumedBefore := 0, sliceCu := 7,
      kind := .guarded1 (witnessGuard 8) } := rfl

private theorem witnessParent_s1 : witnessParent.slices[1]! =
    { startPc := 7, endPc := 8, cuConsumedBefore := 7, sliceCu := 1,
      kind := .plain } := rfl

private theorem witnessChild_s0 : witnessChild.slices[0]! =
    { startPc := 8, endPc := 11, cuConsumedBefore := 0, sliceCu := 3,
      kind := .guarded1 (witnessGuard 24) } := rfl

/-- Non-vacuous witness: `edge?` succeeds and widens the parent guard from span `8` to `24`
    when parent and child guarded slices mix `.fastWinLoad`, `.alu64Imm`, `.alu64Reg`,
    `.alu32Imm`, `.endian`, `.nop`, `.fastFrameLoad`, and `.fastFrameStoreReg`. -/
theorem edge_mixed_slice_witness (ir : PackedIrProg)
    (h0 : ir.getSlot 0 = .fastWinLoad 0 .b8 2 1 0 0)
    (h1 : ir.getSlot 1 = .alu64Imm .add 2 16)
    (h2 : ir.getSlot 2 = .alu64Reg .xor 2 3)
    (h3 : ir.getSlot 3 = .alu32Imm .rsh 2 4)
    (h4 : ir.getSlot 4 = .endian .be64 2)
    (h5 : ir.getSlot 5 = .fastFrameLoad .b8 4 (-8))
    (h6 : ir.getSlot 6 = .fastFrameStoreReg .b8 2 (-16))
    (h7 : ir.getSlot 7 = .jcc64Imm .ne 2 4 0)
    (h8 : ir.getSlot 8 = .fastWinLoad 0 .b8 5 1 16 16)
    (h9 : ir.getSlot 9 = .alu64Imm .lsh 5 1)
    (h10 : ir.getSlot 10 = .nop 1) :
    edge? ir witnessParent witnessChild (.guarded1 (witnessGuard 24)) =
      some (.guarded1 (witnessGuard 24)) := by
  have hcleanP : cleanLoads ir (.guarded1 (witnessGuard 24)) 0 7 = true := by
    simp only [cleanLoads, h0, h1, h2, h3, h4, h5, h6, witnessGuard,
      cleanSlot, cleanAlu64Imm, cleanAlu32Imm, cleanAluReg, preservesBase]
    decide
  have hcleanC : cleanLoads ir (.guarded1 (witnessGuard 24)) 8 3 = true := by
    simp only [cleanLoads, h8, h9, h10, witnessGuard,
      cleanSlot, cleanAlu64Imm, preservesBase]
    decide
  have hjcc : isConditional (ir.getSlot witnessParent.slices[1]!.startPc.toNat) = true := by
    rw [witnessParent_s1]; change isConditional (ir.getSlot 7) = true; rw [h7]; rfl
  have hk : candidate witnessParent.slices[0]!.kind (.guarded1 (witnessGuard 24)) =
      .guarded1 (witnessGuard 24) := by decide
  have hg1 : (witnessParent.endPc == witnessChild.startPc && witnessParent.slices.size == 2 &&
      !witnessChild.slices.isEmpty) = true := by decide
  have hg2 : (witnessParent.slices[0]!.startPc == witnessParent.startPc &&
      witnessParent.slices[0]!.endPc == witnessParent.slices[1]!.startPc &&
      witnessParent.slices[1]!.kind == SliceKind.plain &&
      witnessParent.slices[1]!.endPc == witnessParent.endPc &&
      witnessParent.slices[1]!.startPc.toNat + 1 == witnessParent.slices[1]!.endPc.toNat &&
      isConditional (ir.getSlot witnessParent.slices[1]!.startPc.toNat) &&
      witnessChild.slices[0]!.startPc == witnessChild.startPc &&
      eligible witnessParent.slices[0]!.kind &&
      eligible witnessChild.slices[0]!.kind &&
      eligible (SliceKind.guarded1 (witnessGuard 24))) = true := by
    rw [hjcc]; decide
  have hg3 : (eligible (SliceKind.guarded1 (witnessGuard 24)) &&
      coversSlice (SliceKind.guarded1 (witnessGuard 24)) witnessParent.slices[0]!.kind &&
      coversSlice (SliceKind.guarded1 (witnessGuard 24)) (SliceKind.guarded1 (witnessGuard 24)) &&
      cleanLoads ir (SliceKind.guarded1 (witnessGuard 24))
        witnessParent.slices[0]!.startPc.toNat (witnessParent.slices[0]!.endPc.toNat - witnessParent.slices[0]!.startPc.toNat) &&
      cleanLoads ir (SliceKind.guarded1 (witnessGuard 24))
        witnessChild.slices[0]!.startPc.toNat (witnessChild.slices[0]!.endPc.toNat - witnessChild.slices[0]!.startPc.toNat)) = true := by
    rw [witnessParent_s0, witnessChild_s0]
    change (_ && cleanLoads ir (.guarded1 (witnessGuard 24)) 0 7 && cleanLoads ir (.guarded1 (witnessGuard 24)) 8 3) = true
    rw [hcleanP, hcleanC]; decide
  simp only [edge?, guard, pure, bind, Option.bind, hg1, hg2, hk, hg3, ↓reduceIte]

/-- Negative witness: `edge?` rejects a guarded slice containing a variable register shift
    (`.alu64Reg .lsh`, which clobbers `rcx` / `win1` on x86-64). -/
theorem edge_rejects_varshift_witness (ir : PackedIrProg)
    (h1 : ir.getSlot 1 = .alu64Reg .lsh 2 3) :
    edge? ir witnessParent witnessChild (.guarded1 (witnessGuard 24)) = none := by
  cases he : edge? ir witnessParent witnessChild (.guarded1 (witnessGuard 24)) with
  | none => rfl
  | some k =>
    have hl := (edge_coverage he).2.2.2.1
    rw [witnessParent_s0] at hl
    have hc : cleanSlot k (ir.getSlot 1) = true := cleanLoads_at hl 1 (by decide) (by decide)
    rw [h1] at hc
    cases hc

private def smallParent : MachBlock :=
  { blockId := 0, startPc := 0, endPc := 4, blockMaxCu := 4, liveIn := 0, liveOut := 0
    slices := #[
      { startPc := 0, endPc := 3, cuConsumedBefore := 0, sliceCu := 3,
        kind := .guarded1 (witnessGuard 8) },
      { startPc := 3, endPc := 4, cuConsumedBefore := 3, sliceCu := 1,
        kind := .plain }
    ] }

private def smallChild : MachBlock :=
  { blockId := 1, startPc := 4, endPc := 6, blockMaxCu := 2, liveIn := 0, liveOut := 0
    slices := #[
      { startPc := 4, endPc := 6, cuConsumedBefore := 0, sliceCu := 2,
        kind := .guarded1 (witnessGuard 24) }
    ] }

private def encode6 (o0 o1 o2 o3 o4 o5 : IrOpView) : ByteArray :=
  let push (acc : Array UInt8) (op : IrOpView) : Array UInt8 :=
    let (lo, hi) := op.encodeSlot
    let push64 (a : Array UInt8) (w : UInt64) : Array UInt8 :=
      (((((((a.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
        (w >>> 48).toUInt8).push (w >>> 56).toUInt8
    push64 (push64 acc lo) hi
  ByteArray.mk (push (push (push (push (push (push #[] o0) o1) o2) o3) o4) o5)

/-- Concrete `PackedIrProg` instantiation proving `edge?` returns `some` on an actual
    encoded program mixing `.fastWinLoad`, `.alu64Imm`, `.fastFrameLoad`, and `.alu64Reg`. -/
private def smallWitnessIr : PackedIrProg :=
  { version := .v3, entryPc := 0, numSlots := 6,
    slots := encode6
      (.fastWinLoad 0 .b8 2 1 0 0)
      (.alu64Imm .add 2 16)
      (.fastFrameLoad .b8 4 (-8))
      (.jcc64Imm .ne 2 4 0)
      (.fastWinLoad 0 .b8 5 1 16 16)
      (.alu64Reg .xor 5 2),
    leaders := BitSet.empty 6, rawText := ByteArray.empty }

theorem edge_mixed_slice_concrete :
    edge? smallWitnessIr smallParent smallChild (.guarded1 (witnessGuard 24)) =
      some (.guarded1 (witnessGuard 24)) := by
  decide

#trjitt_verify_axioms edge_mixed_slice_witness
#trjitt_verify_axioms edge_rejects_varshift_witness
#trjitt_verify_axioms edge_mixed_slice_concrete

end Witness

end Trjitt.Backend.WindowEdges
