import Trjitt.Backend.HostSim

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

def safeAlu (a : AluOp) : Bool :=
  a != .div && a != .mod && a != .sdiv && a != .smod && a != .uhmul && a != .shmul

/-- Guest registers an operation writes. A fused latch writes its ALU destination unless it is
    the test `and`; `IrOpView.defRegMask` records exactly that. -/
def written (op : IrOpView) : UInt16 := op.defRegMask

def keeps (op : IrOpView) (g : WindowGuardPlan) : Bool :=
  g.baseReg.toNat < 10 && g.winSlot.toNat < 2 && !g.clobbersHostReg &&
    (written op &&& IrOpView.regBit g.baseReg) == 0 &&
    !(if g.winSlot == 0 then op.clobbersX64Rdx else op.clobbersX64Rcx)

def preserves (k : SliceKind) (op : IrOpView) : Bool :=
  match k with
  | .plain => true
  | .guarded1 a => keeps op a
  | .guarded2 a b => a.winSlot != b.winSlot && keeps op a && keeps op b

def supported (allowMemory : Bool) : IrOpView → Bool
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => allowMemory
  | .nop .. | .endian .. | .lddw .. | .fastFrameLoad .. | .fastFrameStoreReg ..
  | .fastFrameStoreImm .. => true
  -- A loop that moves the frame pointer keeps the scalar code.
  | .alu64Imm a dst _ => safeAlu a && dst != 10
  | .alu32Imm a .. | .alu64Reg a .. | .alu32Reg a .. => safeAlu a
  | _ => false

def dest? (pc : Nat) : IrOpView → Option Nat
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

/-- Successive copies related by `T`, with their summed fuel. -/
inductive Trips (T : Nat → PackedIrState → PackedIrState → Prop) :
    Nat → Nat → PackedIrState → PackedIrState → Prop
  | nil (a : PackedIrState) : Trips T 0 0 a a
  | cons {j f g : Nat} {a b e : PackedIrState} : T f a b → Trips T j g b e →
      Trips T (j+1) (f+g) a e

/-- Consecutive trips are one trip that debits their sum. -/
theorem Trips.trip {S : PackedSemantics} {ir : PackedIrProg} {sys : SyscallHandler}
    {cost : Nat} {T : Nat → PackedIrState → PackedIrState → Prop} {j f : Nat}
    {a e : PackedIrState} (run : Trips T j f a e)
    (trip : ∀ f x y, T f x y → Trip S ir sys cost f x y) : Trip S ir sys (j * cost) f a e := by
  induction run with
  | nil a =>
    exact ⟨by rw [Nat.zero_mul]; exact (Int.sub_zero _).symm, fun rest => by rw [Nat.zero_add]⟩
  | cons t _ ih =>
    have one := trip _ _ _ t
    refine ⟨?_, fun rest => ?_⟩
    · rw [ih.debit, one.debit, Nat.succ_mul]
      omega
    · rw [Nat.add_assoc, one.run, ih.run]

/-- Compose simulations of the copies that re-enter, starting at label `i`.
    The entry relation may include a live pointer and may differ at every
    label. Units for the remaining copies fund each of them. -/
theorem Trips.sim {σ : Type} {M : HostMachine σ} {S : PackedSemantics}
    {ir : PackedIrProg} {sys : SyscallHandler} {cost n : Nat}
    {T : Nat → PackedIrState → PackedIrState → Prop} {j f : Nat} {a e : PackedIrState}
    (run : Trips T j f a e) (trip : ∀ f x y, T f x y → Trip S ir sys cost f x y)
    (R : Nat → PackedIrState → σ → Prop)
    (one : ∀ i x y f s, i < n → T f x y → (cost : Int) ≤ x.vm.cu.toInt → R i x s →
      ∃ k t, StepN M k s t ∧ R (i+1) y t)
    {i : Nat} {s : σ} (few : i + j ≤ n) (budget : ((j * cost : Nat) : Int) ≤ a.vm.cu.toInt)
    (start : R i a s) :
    (∃ k t, StepN M k s t ∧ R (i+j) e t) ∧
    e.vm.cu.toInt = a.vm.cu.toInt - (j * cost : Nat) ∧
    ∀ rest, S.runState ir sys (f + rest) a = S.runState ir sys rest e := by
  induction run generalizing i s with
  | nil a =>
    refine ⟨⟨0, s, .zero s, start⟩, ?_, fun rest => ?_⟩
    · rw [Nat.zero_mul]
      exact (Int.sub_zero _).symm
    · rw [Nat.zero_add]
  | @cons j f g a b e t _ ih =>
    rw [Nat.succ_mul] at budget ⊢
    have debit := (trip _ _ _ t).debit
    obtain ⟨_, _, p, r⟩ := one i _ _ _ _ (by omega) t (by omega) start
    obtain ⟨⟨_, _, q, fin⟩, cu, go⟩ := ih (i := i+1) (by omega) (by omega) r
    refine ⟨⟨_, _, p.trans q, ?_⟩, by omega, fun rest => ?_⟩
    · rw [show i + (j+1) = i + 1 + j by omega]
      exact fin
    · rw [Nat.add_assoc, (trip _ _ _ t).run, go]

/-- The threshold funds every prefix of the batch, so no copy after the
    guard needs its own check, and a shorter prefix still funds the next. -/
theorem trips_sim {σ : Type} {M : HostMachine σ} {S : PackedSemantics}
    {ir : PackedIrProg} {sys : SyscallHandler} {cost : UInt32}
    {T : Nat → PackedIrState → PackedIrState → Prop} {j f : Nat} {a e : PackedIrState}
    (small : cost ≤ 0x1fffffff) (budget : (threshold cost).toNat ≤ a.vm.cu.toInt)
    (run : Trips T j f a e) (few : j ≤ copies.length)
    (trip : ∀ f x y, T f x y → Trip S ir sys cost.toNat f x y)
    (R : Nat → PackedIrState → σ → Prop)
    (one : ∀ i x y f s, i < copies.length → T f x y →
      (cost.toNat : Int) ≤ x.vm.cu.toInt → R i x s →
      ∃ k t, StepN M k s t ∧ R (i+1) y t)
    {s : σ} (start : R 0 a s) :
    (∃ k t, StepN M k s t ∧ R j e t) ∧
    e.vm.cu.toInt = a.vm.cu.toInt - (j * cost.toNat : Nat) ∧
    (j < copies.length → (cost.toNat : Int) ≤ e.vm.cu.toInt) ∧
    ∀ rest, S.runState ir sys (f + rest) a = S.runState ir sys rest e := by
  rw [(threshold_exact cost small).1] at budget
  have fits := Nat.mul_le_mul_right cost.toNat few
  obtain ⟨host, cu, go⟩ := run.sim trip R one (i := 0) (by omega) (by omega) start
  rw [Nat.zero_add] at host
  refine ⟨host, cu, fun more => ?_, go⟩
  have next := Nat.mul_le_mul_right cost.toNat (Nat.succ_le_of_lt more)
  rw [Nat.succ_mul] at next
  omega

#trjitt_verify_axioms threshold_exact
#trjitt_verify_axioms Trips.trip
#trjitt_verify_axioms Trips.sim
#trjitt_verify_axioms trips_sim

end Trjitt.Backend.LoopSuperblock
