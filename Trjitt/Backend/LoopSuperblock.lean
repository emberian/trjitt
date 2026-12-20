import Trjitt.Backend.VerifiedTarget

/-! Private loop entries and bounded CU batching. A public PC never denotes
    the checked entry. A guard failure executes the scalar cold path and
    branches through the public entry again. -/

namespace Trjitt.Backend.LoopSuperblock

open Trjitt.Ir Trjitt.Sbpf

/-- First three copies test for exit. The final copy tests for another batch. -/
def copies : List Bool := [true, true, true, false]

def threshold (cost : UInt32) : UInt32 := 4 * cost

def guarded : SliceKind → Bool
  | .plain => false
  | _ => true

private def safeAlu (a : AluOp) : Bool :=
  a != .div && a != .mod && a != .sdiv && a != .smod && a != .uhmul && a != .shmul

/-- A fused latch writes its ALU destination even though it ends a block. -/
def written (op : IrOpView) : UInt16 :=
  match op with
  | .fusedCmpBranch _ _ _ _ dst .. => IrOpView.regBit dst
  | _ => op.defRegMask

def keeps (op : IrOpView) (g : WindowGuardPlan) : Bool :=
  g.baseReg.toNat < 10 && g.winSlot.toNat < 2 && !g.clobbersHostReg &&
    (written op &&& IrOpView.regBit g.baseReg) == 0 &&
    !(if g.winSlot == 0 then op.clobbersX64Rdx else op.clobbersX64Rcx)

def preserves (k : SliceKind) (op : IrOpView) : Bool :=
  match k with
  | .plain => true
  | .guarded1 a => keeps op a
  | .guarded2 a b => a.winSlot != b.winSlot && keeps op a && keeps op b

private def supported (allowMemory : Bool) : IrOpView → Bool
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => allowMemory
  | .nop .. | .endian .. | .lddw .. | .fastFrameLoad .. | .fastFrameStoreReg ..
  | .fastFrameStoreImm .. => true
  | .alu64Imm a .. | .alu32Imm a .. | .alu64Reg a .. | .alu32Reg a .. => safeAlu a
  | _ => false

private def dest? (pc : Nat) : IrOpView → Option Nat
  | .jcc64Imm _ _ off _ | .jcc32Imm _ _ off _
  | .jcc64Reg _ _ _ off | .jcc32Reg _ _ _ off => some (jumpTargetPc pc off)
  | .fusedCmpBranch _ _ a _ _ _ off .. =>
    if safeAlu a then some (jumpTargetPc (pc+1) off) else none
  | _ => none

structure Tail where
  pc : Nat
  target : Nat
  deriving Inhabited

/-- Walk actual operation boundaries, including LDDW and fused latches.
    Reject any interior transfer, helper, incompatible probe or variable CU. -/
def scan (ir : PackedIrProg) (kind : SliceKind) (allowMemory : Bool)
    (stop : Nat) : Nat → Nat → Nat → Option Tail
  | 0, _, _ => none
  | n+1, pc, cu =>
    let op := ir.getSlot pc
    let next := pc + op.slotStride
    if pc < stop ∧ preserves kind op = true ∧ op.maxCu ≤ cu then
      if next = stop then
        if op.maxCu == cu then (dest? pc op).map (⟨pc, ·⟩) else none
      else if supported allowMemory op then
        scan ir kind allowMemory stop n next (cu-op.maxCu)
      else none
    else none

/-- A conditional second block can be reached independently. The fast path
    receives a private copy, leaving all canonical ingress checks intact. -/
structure Plan where
  first : Tail
  second : Option Tail
  unroll : Bool
  deriving Inhabited

def select? (ir : PackedIrProg) (b : MachBlock) (kind : SliceKind)
    (child : Option MachBlock) : Option Plan := do
  let start := b.startPc.toNat
  let stop := b.endPc.toNat
  let len := stop - start
  guard (0 < len && stop ≤ ir.numSlots && 0 < b.blockMaxCu && b.blockMaxCu ≤ 0x1fffffff)
  -- Drop non-latches before traversing a body. The final slot of a
  -- fused branch can be empty, so inspect its head too.
  let candidate := fun pc => match dest? pc (ir.getSlot pc) with
    | some d => d == start || (guarded kind && child.isSome)
    | none => false
  guard (candidate (stop-1) || (len ≥ 2 && candidate (stop-2)))
  if guarded kind then
    guard (b.slices.size == 2 && b.slices[0]!.startPc == b.startPc &&
      b.slices[0]!.kind == kind && b.slices[1]!.kind == .plain)
  else
    guard (len ≤ 12 && b.slices.all (·.kind == .plain))
  let t ← scan ir kind (guarded kind) stop len start b.blockMaxCu.toNat
  if guarded kind then
    guard (b.slices[0]!.endPc.toNat == t.pc && b.slices[1]!.startPc.toNat == t.pc)
  if t.target == start then return ⟨t, none, len ≤ 12⟩
  guard (guarded kind)
  let c ← child
  let endPc := c.endPc.toNat
  guard (c.startPc == b.endPc && endPc ≤ ir.numSlots && 0 < c.blockMaxCu &&
    endPc - stop ≤ 12 && c.slices.all (·.kind == .plain))
  let u ← scan ir kind false endPc (endPc-stop) stop c.blockMaxCu.toNat
  guard (u.target == start)
  return ⟨t, some u, false⟩

/-- The exact slots traversed by a successful scan. -/
inductive Visited (ir : PackedIrProg) (stop : Nat) : Nat → Nat → Prop
  | head (pc) : Visited ir stop pc pc
  | next {pc q} : pc + (ir.getSlot pc).slotStride < stop →
      Visited ir stop (pc + (ir.getSlot pc).slotStride) q → Visited ir stop pc q

theorem scan_preserves {ir : PackedIrProg} {k : SliceKind} {mem : Bool}
    {stop pc q cu n : Nat} {t : Tail}
    (ok : scan ir k mem stop n pc cu = some t) (visit : Visited ir stop pc q) :
    preserves k (ir.getSlot q) = true := by
  induction n generalizing pc cu with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i h
    have keep := h.2.1
    cases visit with
    | head => exact keep
    | next lt v =>
      split at ok
      · omega
      split at ok <;> try contradiction
      exact ih ok v

#trjitt_verify_axioms scan_preserves

theorem threshold_exact (cost : UInt32) (small : cost ≤ 0x1fffffff) :
    (threshold cost).toNat = copies.length * cost.toNat ∧
    (threshold cost).toNat < 2^31 := by
  have bound : cost.toNat ≤ 536870911 := small
  rw [threshold, UInt32.toNat_mul]
  change 4 * cost.toNat % 4294967296 = 4 * cost.toNat ∧
    4 * cost.toNat % 4294967296 < 2147483648
  omega

/-- The packed part of one successful iteration. Consumption is separate
    from fuel because a fused operation can represent multiple guest steps. -/
structure Trip (S : PackedSemantics) (ir : PackedIrProg) (sys : SyscallHandler)
    (cost fuel : Nat) (a b : PackedIrState) : Prop where
  debit : b.vm.cu.toInt = a.vm.cu.toInt - cost
  run : ∀ rest, S.runState ir sys (fuel + rest) a = S.runState ir sys rest b

/-- Compose simulations of successive copies. The entry relation may include
    a live pointer and may differ at every label. The last copy can exit. -/
theorem four_trips {σ : Type} {M : HostMachine σ} {S : PackedSemantics}
    {ir : PackedIrProg} {sys : SyscallHandler} {cost : UInt32}
    {f₀ f₁ f₂ f₃ : Nat} {a b c d e : PackedIrState}
    (small : cost ≤ 0x1fffffff) (budget : (threshold cost).toNat ≤ a.vm.cu.toInt)
    (t₀ : Trip S ir sys cost.toNat f₀ a b) (t₁ : Trip S ir sys cost.toNat f₁ b c)
    (t₂ : Trip S ir sys cost.toNat f₂ c d) (t₃ : Trip S ir sys cost.toNat f₃ d e)
    (R : Nat → PackedIrState → σ → Prop)
    (one : ∀ i x y f s, i < copies.length → Trip S ir sys cost.toNat f x y →
      (cost.toNat : Int) ≤ x.vm.cu.toInt → R i x s →
      ∃ k t, StepN M k s t ∧ R (i+1) y t)
    {s : σ} (start : R 0 a s) :
    (∃ k t, StepN M k s t ∧ R 4 e t) ∧
    e.vm.cu.toInt = a.vm.cu.toInt - 4 * cost.toNat ∧
    ∀ rest, S.runState ir sys (f₀ + (f₁ + (f₂ + (f₃ + rest)))) a =
      S.runState ir sys rest e := by
  rw [(threshold_exact cost small).1, show copies.length = 4 from rfl] at budget
  have h₀ := t₀.debit
  have h₁ := t₁.debit
  have h₂ := t₂.debit
  have h₃ := t₃.debit
  obtain ⟨_, _, p, r₁⟩ := one 0 _ _ _ _ (by decide) t₀ (by omega) start
  obtain ⟨_, _, q, r₂⟩ := one 1 _ _ _ _ (by decide) t₁ (by omega) r₁
  obtain ⟨_, _, r, r₃⟩ := one 2 _ _ _ _ (by decide) t₂ (by omega) r₂
  obtain ⟨_, _, u, fin⟩ := one 3 _ _ _ _ (by decide) t₃ (by omega) r₃
  refine ⟨⟨_, _, ((p.trans q).trans r).trans u, fin⟩, by omega, ?_⟩
  intro rest
  rw [t₀.run, t₁.run, t₂.run, t₃.run]

#trjitt_verify_axioms threshold_exact
#trjitt_verify_axioms four_trips

end Trjitt.Backend.LoopSuperblock
