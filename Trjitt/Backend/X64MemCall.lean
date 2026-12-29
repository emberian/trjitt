-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemRoutine

/-!
# Wrapper-Call Memory Routines (`Trjitt.Backend.X64MemCall`)

A Solana sBPF program's `memcpy`, `memmove`, `memset`, and `memcmp` wrappers are 4-, 5-, and
8-slot functions around the corresponding `sol_mem*` syscall. `shapeAt` recognizes them directly
on `PackedIrProg.getSlot`, and `callAt` specializes direct `.callImm` sites to a shared per-image
routine keyed by `(kind, len, dst, src, fill, apart, callee)`.

The routine runs on `main`'s `r15 = cu` ABI at the exact call site (`mov ecx, pc; call stub`),
preserving every guest register, `rcx` (for exact `callDepthExceeded` `halt_pc`), and `r15`
before committing:
1. Checks host leave (`[ctx + 0xC0] == -2`, `TRJITT_HOST_ANSWER_MEM`) so arbitrary syscall
   handlers (`answers = false`) fall straight through to the callee prologue.
2. Checks call depth (`[rsp + 48] < maxCallDepth - 1`) before touching `rcx`.
3. Compares `r15` and `units` as unsigned values. A smaller value takes the real wrapper.
   A negative signed balance passes this guard. The later meter test or exit handles exhaustion.
4. For any refusal (host without leave, max depth, insufficient budget, overlap, unopened store
   region, out-of-range length), jumps directly to the callee prologue with `r15` untouched.
-/

namespace Trjitt.Backend.X64MemCall

open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Ir Trjitt.Sbpf
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64SsePubkey Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64MemRoutine Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec (CodeBuf)

/-! ## 1. Wrapper Shapes & Specialization Keys -/

inductive Kind where
  | copy | move | set | cmp
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

/-- What straight-line block analysis proves about an operand before the call:
    nothing (`.any`), inside the caller's own stack frame (`.frame`), or a fixed flat region
    (`1 = rodata`, `2 = stack`, `3 = heap`). -/
inductive Side where
  | any
  | frame
  | region (i : UInt8)
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

/-- Shared routine key. `len = 0` selects the variable-length routine (length in `r3`). -/
structure Key where
  kind   : Kind
  len    : UInt32
  dst    : Side
  src    : Side
  fill   : UInt8
  /-- The operands are statically known not to overlap. -/
  apart  : Bool
  callee : UInt32
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

deriving instance ReflBEq, LawfulBEq for Kind
deriving instance ReflBEq, LawfulBEq for Side
deriving instance ReflBEq, LawfulBEq for Key

/-- Compute units consumed inside the wrapper (wrapper slots + 10-CU base syscall cost). -/
def Kind.units : Kind → Nat
  | .copy | .move => 14
  | .set => 15
  | .cmp => 18

/-- Recognize the standard 4-, 5-, and 8-slot sBPF memory wrappers directly on `ir.getSlot`
    (accepting both unoptimized and `FusedPipeline`-optimized forms of `memcmp`). -/
def shapeAt (ir : PackedIrProg) (t : Nat) : Option Kind :=
  let s (i : Nat) : IrOpView := ir.getSlot (t + i)
  let save : Prop := s 0 = .alu64Reg .mov 6 1
  let back (i : Nat) : Prop := s i = .alu64Reg .mov 0 6 ∧ s (i + 1) = .exit
  if t + 4 ≤ ir.numSlots ∧ save ∧ s 1 = .callSyscall SYS_SOL_MEMCPY ∧ back 2 then
    some .copy
  else if t + 4 ≤ ir.numSlots ∧ save ∧ s 1 = .callSyscall SYS_SOL_MEMMOVE ∧ back 2 then
    some .move
  else if t + 5 ≤ ir.numSlots ∧ save ∧ s 1 = .alu64Imm .and 2 255 ∧
      s 2 = .callSyscall SYS_SOL_MEMSET ∧ back 3 then
    some .set
  else if t + 8 ≤ ir.numSlots ∧
      (s 0 = .stImm .b4 10 (-4) 0 ∨ s 0 = .fastFrameStoreImm .b4 (-4) 0) ∧
      ((s 1 = .alu64Reg .mov 4 10 ∧ s 2 = .alu64Imm .add 4 (-4)) ∨
       s 1 = .macroOp .leaImm64 2 2 2 4 10 0 0 ((-4 : Int32).toUInt32) 0) ∧
      s 3 = .callSyscall SYS_SOL_MEMCMP ∧
      (s 4 = .ldx .b4 0 10 (-4) ∨ s 4 = .fastFrameLoad .b4 0 (-4)) ∧
      ((s 5 = .alu64Imm .lsh 0 32 ∧ s 6 = .alu64Imm .arsh 0 32) ∨
       s 5 = .macroOp .sextShift64 2 2 2 0 0 0 0 32 0) ∧
      s 7 = .exit then
    some .cmp
  else none

/-! ## 2. Intra-Block Operand Abstract Domain -/

inductive Val where
  | none
  | const (v : UInt64)
  | frame (off : Int)
  deriving BEq, DecidableEq, Inhabited, Repr

def Val.add (v : Val) (d : Int32) : Val :=
  match v with
  | .none => .none
  | .const c => .const (c + (Int64.ofInt d.toInt).toUInt64)
  | .frame o => .frame (o + d.toInt)

/-- Abstract transfer of one `IrOpView` over `vs : Array Val` (`vs[0..9]` = `r0..r9`, `vs[10]` = `r10`).
    If `r10` is modified (or a call/exit occurs), clears the whole table so no `.frame o` goes stale. -/
def after (op : IrOpView) (vs : Array Val) : Array Val :=
  let blank := Array.replicate 11 Val.none
  let get (r : Sbpf.Reg) : Val := vs[r.toNat]?.getD .none
  let put (r : Sbpf.Reg) (v : Val) : Array Val :=
    if r.toNat < 10 then vs.set! r.toNat v
    else if r.toNat == 10 then blank
    else vs
  match op with
  | .alu64Imm .mov d i => put d (.const (Int64.ofInt i.toInt).toUInt64)
  | .alu32Imm .mov d i => put d (.const i.toUInt32.toUInt64)
  | .lddw d v => put d (.const v)
  | .alu64Reg .mov d s => put d (get s)
  | .alu64Imm .add d i => put d ((get d).add i)
  | .frameBump _ | .callImm _ | .callSyscall _ | .callReg _ | .exit => blank
  | .macroOp .leaImm64 _ _ _ d s _ _ i _ => put d ((get s).add (Int32.ofUInt32 i))
  | _ =>
    let m := op.defRegMask
    if m &&& ((1 : UInt16) <<< 10) != 0 then blank
    else (List.range 10).foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs

/-- Abstract register values just before slot `pc` of the basic block starting at `start`. -/
def valuesAt (ir : PackedIrProg) (start pc : Nat) : Array Val :=
  let clean := (Array.replicate 11 Val.none).set! 10 (.frame 0)
  let rec go : Nat → Nat → Array Val → Array Val
    | 0, _, _ => clean
    | f + 1, q, vs =>
      if q == pc then vs else if q > pc then clean else
      let op := ir.getSlot q
      go f (q + max 1 op.slotStride) (after op vs)
  go (pc - start + 1) start clean

section FastFront

/-! ### 4.1 Unboxed Tag-Prefiltered `shapeAtFast` (`0` `IrOpView` allocations on non-wrappers) -/

private theorem raw_tag_of_getSlot_eq {ir : PackedIrProg} {q : Nat} {op : IrOpView} :
    ir.getSlot q = op →
    match op with
    | .alu64Imm .. => (ir.getSlotRaw q).1.toUInt8 = 1
    | .alu64Reg .. => (ir.getSlotRaw q).1.toUInt8 = 2
    | .stImm .. => (ir.getSlotRaw q).1.toUInt8 = 9
    | .callSyscall .. => (ir.getSlotRaw q).1.toUInt8 = 16
    | .fastFrameStoreImm .. => (ir.getSlotRaw q).1.toUInt8 = 23
    | _ => True := by
  intro h
  unfold PackedIrProg.getSlot IrOpView.decodeSlot IrOpView.byte0 at h
  dsimp only at h
  generalize htag : (ir.getSlotRaw q).1.toUInt8 = tag at h ⊢
  split at h <;> subst h <;> first | rfl | trivial

@[noinline] private def eqOp (a b : IrOpView) : Bool := decide (a = b)

@[noinline] private def slotAt (ir : PackedIrProg) (q : Nat) : IrOpView := ir.getSlot q

private theorem eqOp_eq_true (a b : IrOpView) : (eqOp a b = true) ↔ (a = b) :=
  decide_eq_true_iff

private theorem eqOp_eq_false {a b : IrOpView} (h : a ≠ b) : eqOp a b = false :=
  decide_eq_false h

set_option maxHeartbeats 1000000 in
private def shapeAtBody (ir : PackedIrProg) (t : Nat) : Option Kind :=
  let s0 := slotAt ir t
  let s1 := slotAt ir (t + 1)
  let s2 := slotAt ir (t + 2)
  let s3 := slotAt ir (t + 3)
  let save : Bool := eqOp s0 (.alu64Reg .mov 6 1)
  if decide (t + 4 ≤ ir.numSlots) && save && eqOp s1 (.callSyscall SYS_SOL_MEMCPY) &&
      eqOp s2 (.alu64Reg .mov 0 6) && eqOp s3 .exit then
    some .copy
  else if decide (t + 4 ≤ ir.numSlots) && save && eqOp s1 (.callSyscall SYS_SOL_MEMMOVE) &&
      eqOp s2 (.alu64Reg .mov 0 6) && eqOp s3 .exit then
    some .move
  else if decide (t + 5 ≤ ir.numSlots) && save && eqOp s1 (.alu64Imm .and 2 255) &&
      eqOp s2 (.callSyscall SYS_SOL_MEMSET) &&
      eqOp s3 (.alu64Reg .mov 0 6) && eqOp (slotAt ir (t + 4)) .exit then
    some .set
  else if decide (t + 8 ≤ ir.numSlots) &&
      (eqOp s0 (.stImm .b4 10 (-4) 0) || eqOp s0 (.fastFrameStoreImm .b4 (-4) 0)) &&
      ((eqOp s1 (.alu64Reg .mov 4 10) && eqOp s2 (.alu64Imm .add 4 (-4))) ||
       eqOp s1 (.macroOp .leaImm64 2 2 2 4 10 0 0 ((-4 : Int32).toUInt32) 0)) &&
      eqOp s3 (.callSyscall SYS_SOL_MEMCMP) &&
      (let s4 := slotAt ir (t + 4)
       eqOp s4 (.ldx .b4 0 10 (-4)) || eqOp s4 (.fastFrameLoad .b4 0 (-4))) &&
      (let s5 := slotAt ir (t + 5)
       (eqOp s5 (.alu64Imm .lsh 0 32) && eqOp (slotAt ir (t + 6)) (.alu64Imm .arsh 0 32)) ||
       eqOp s5 (.macroOp .sextShift64 2 2 2 0 0 0 0 32 0)) &&
      eqOp (slotAt ir (t + 7)) .exit then
    some .cmp
  else none

private theorem shapeAtBody_eq (ir : PackedIrProg) (t : Nat) :
    shapeAtBody ir t = shapeAt ir t := by
  unfold shapeAtBody shapeAt slotAt
  dsimp only [Nat.add_zero]
  simp only [Bool.and_eq_true, Bool.or_eq_true, eqOp_eq_true, decide_eq_true_eq, and_assoc]

private def shapeAtFast (ir : PackedIrProg) (t : Nat) : Option Kind :=
  if !(decide (t + 4 ≤ ir.numSlots)) then none
  else
    let tag0 := (ir.getSlotRaw t).1.toUInt8
    if tag0 == 2 then
      let tag1 := (ir.getSlotRaw (t + 1)).1.toUInt8
      if tag1 == 16 || (tag1 == 1 && (ir.getSlotRaw (t + 2)).1.toUInt8 == 16) then
        shapeAtBody ir t
      else none
    else if tag0 == 9 || tag0 == 23 then
      if decide (t + 8 ≤ ir.numSlots) && (ir.getSlotRaw (t + 3)).1.toUInt8 == 16 then
        shapeAtBody ir t
      else none
    else none

@[csimp] theorem shapeAt_eq_fast : @shapeAt = @shapeAtFast := by
  funext ir t
  rw [← shapeAtBody_eq]
  unfold shapeAtFast
  by_cases h4 : t + 4 ≤ ir.numSlots
  · simp only [decide_eq_true h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht0 : ((ir.getSlotRaw t).1.toUInt8 == 2) = true
    · simp only [ht0, ↓reduceIte]
      by_cases ht1 : (((ir.getSlotRaw (t + 1)).1.toUInt8 == 16) ||
          (((ir.getSlotRaw (t + 1)).1.toUInt8 == 1) && ((ir.getSlotRaw (t + 2)).1.toUInt8 == 16))) = true
      · simp only [ht1, ↓reduceIte]
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        have h02 : (ir.getSlotRaw t).1.toUInt8 = 2 := beq_iff_eq.mp ht0
        have hnot16 : (ir.getSlotRaw (t + 1)).1.toUInt8 ≠ 16 := by
          intro he; rw [he] at ht1; simp at ht1
        have hnotSet : ¬ ((ir.getSlotRaw (t + 1)).1.toUInt8 = 1 ∧ (ir.getSlotRaw (t + 2)).1.toUInt8 = 16) := by
          rintro ⟨ha, hb⟩; rw [ha, hb] at ht1; simp at ht1
        have ns1_cpy : eqOp (ir.getSlot (t + 1)) (.callSyscall SYS_SOL_MEMCPY) = false :=
          eqOp_eq_false fun h => hnot16 (raw_tag_of_getSlot_eq h)
        have ns1_mov : eqOp (ir.getSlot (t + 1)) (.callSyscall SYS_SOL_MEMMOVE) = false :=
          eqOp_eq_false fun h => hnot16 (raw_tag_of_getSlot_eq h)
        have ns_set : (eqOp (ir.getSlot (t + 1)) (.alu64Imm .and 2 255) &&
            eqOp (ir.getSlot (t + 2)) (.callSyscall SYS_SOL_MEMSET)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases ha : ir.getSlot (t + 1) = .alu64Imm .and 2 255
          · right
            exact eqOp_eq_false fun hb => hnotSet ⟨raw_tag_of_getSlot_eq ha, raw_tag_of_getSlot_eq hb⟩
          · left; exact eqOp_eq_false ha
        have ns0_st : eqOp (ir.getSlot t) (.stImm .b4 10 (-4) 0) = false :=
          eqOp_eq_false fun h => by have := raw_tag_of_getSlot_eq h; rw [h02] at this; cases this
        have ns0_ff : eqOp (ir.getSlot t) (.fastFrameStoreImm .b4 (-4) 0) = false :=
          eqOp_eq_false fun h => by have := raw_tag_of_getSlot_eq h; rw [h02] at this; cases this
        unfold shapeAtBody slotAt
        dsimp only
        have hset_f : (decide (t + 5 ≤ ir.numSlots) && eqOp (ir.getSlot t) (.alu64Reg .mov 6 1) &&
            eqOp (ir.getSlot (t + 1)) (.alu64Imm .and 2 255) &&
            eqOp (ir.getSlot (t + 2)) (.callSyscall SYS_SOL_MEMSET)) = false := by
          rw [Bool.and_assoc _ (eqOp (ir.getSlot (t + 1)) _) _, ns_set, Bool.and_false]
        simp only [ns1_cpy, ns1_mov, ns0_st, ns0_ff, hset_f, Bool.or_false,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
      have hnot2 : (ir.getSlotRaw t).1.toUInt8 ≠ 2 := fun h => by rw [h] at ht0; simp at ht0
      have ns0_mov : eqOp (ir.getSlot t) (.alu64Reg .mov 6 1) = false :=
        eqOp_eq_false fun h => hnot2 (raw_tag_of_getSlot_eq h)
      by_cases ht9 : (((ir.getSlotRaw t).1.toUInt8 == 9) || ((ir.getSlotRaw t).1.toUInt8 == 23)) = true
      · simp only [ht9, ↓reduceIte]
        by_cases hc3 : (decide (t + 8 ≤ ir.numSlots) && ((ir.getSlotRaw (t + 3)).1.toUInt8 == 16)) = true
        · simp only [hc3, ↓reduceIte]
        · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
          have hnot_cmp : ¬ (t + 8 ≤ ir.numSlots ∧ ir.getSlot (t + 3) = .callSyscall SYS_SOL_MEMCMP) := by
            rintro ⟨h8, hs3⟩
            have ht3 : (ir.getSlotRaw (t + 3)).1.toUInt8 = 16 := raw_tag_of_getSlot_eq hs3
            rw [decide_eq_true h8, ht3] at hc3
            simp at hc3
          unfold shapeAtBody slotAt
          dsimp only
          simp only [ns0_mov, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hcmp
            exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq, eqOp_eq_true] at hcmp
            exact hnot_cmp ⟨hcmp.1.1.1.1.1.1, hcmp.1.1.1.2⟩
          · rfl
      · simp only [ht9, Bool.false_eq_true, ↓reduceIte]
        have hnot9 : (ir.getSlotRaw t).1.toUInt8 ≠ 9 := fun h => by rw [h] at ht9; simp at ht9
        have hnot23 : (ir.getSlotRaw t).1.toUInt8 ≠ 23 := fun h => by rw [h] at ht9; simp at ht9
        have ns0_st : eqOp (ir.getSlot t) (.stImm .b4 10 (-4) 0) = false :=
          eqOp_eq_false fun h => hnot9 (raw_tag_of_getSlot_eq h)
        have ns0_ff : eqOp (ir.getSlot t) (.fastFrameStoreImm .b4 (-4) 0) = false :=
          eqOp_eq_false fun h => hnot23 (raw_tag_of_getSlot_eq h)
        unfold shapeAtBody slotAt
        dsimp only
        simp only [ns0_mov, ns0_st, ns0_ff, Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decide_eq_false h4, Bool.not_false, ↓reduceIte]
    have h5 : ¬ (t + 5 ≤ ir.numSlots) := by omega
    have h8 : ¬ (t + 8 ≤ ir.numSlots) := by omega
    unfold shapeAtBody slotAt
    dsimp only
    simp only [decide_eq_false h4, decide_eq_false h5, decide_eq_false h8,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]

#trjitt_verify_axioms shapeAt_eq_fast

/-! ### 4.2 Flat 11-Register `valuesAtFast` (`0` `List.range 10` or `Array.replicate 11` per slot) -/

private structure VFile where
  r0 : Val
  r1 : Val
  r2 : Val
  r3 : Val
  r4 : Val
  r5 : Val
  r6 : Val
  r7 : Val
  r8 : Val
  r9 : Val
  r10 : Val

private def VFile.blank : VFile :=
  ⟨.none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none⟩

private def VFile.clean : VFile :=
  ⟨.none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .frame 0⟩

private def VFile.toArray (f : VFile) : Array Val :=
  #[f.r0, f.r1, f.r2, f.r3, f.r4, f.r5, f.r6, f.r7, f.r8, f.r9, f.r10]

@[inline] private def VFile.get (f : VFile) (r : Sbpf.Reg) : Val :=
  match r.toNat with
  | 0 => f.r0 | 1 => f.r1 | 2 => f.r2 | 3 => f.r3 | 4 => f.r4
  | 5 => f.r5 | 6 => f.r6 | 7 => f.r7 | 8 => f.r8 | 9 => f.r9
  | 10 => f.r10 | _ => .none

@[inline] private def VFile.put (f : VFile) (r : Sbpf.Reg) (v : Val) : VFile :=
  match r.toNat with
  | 0 => { f with r0 := v } | 1 => { f with r1 := v } | 2 => { f with r2 := v }
  | 3 => { f with r3 := v } | 4 => { f with r4 := v } | 5 => { f with r5 := v }
  | 6 => { f with r6 := v } | 7 => { f with r7 := v } | 8 => { f with r8 := v }
  | 9 => { f with r9 := v } | 10 => VFile.blank | _ => f

@[inline] private def VFile.clearMask (m : UInt16) (f : VFile) : VFile :=
  if m == 0 then f
  else if m &&& ((1 : UInt16) <<< 10) != 0 then VFile.blank
  else
    { r0 := if m &&& ((1 : UInt16) <<< 0) != 0 then .none else f.r0
      r1 := if m &&& ((1 : UInt16) <<< 1) != 0 then .none else f.r1
      r2 := if m &&& ((1 : UInt16) <<< 2) != 0 then .none else f.r2
      r3 := if m &&& ((1 : UInt16) <<< 3) != 0 then .none else f.r3
      r4 := if m &&& ((1 : UInt16) <<< 4) != 0 then .none else f.r4
      r5 := if m &&& ((1 : UInt16) <<< 5) != 0 then .none else f.r5
      r6 := if m &&& ((1 : UInt16) <<< 6) != 0 then .none else f.r6
      r7 := if m &&& ((1 : UInt16) <<< 7) != 0 then .none else f.r7
      r8 := if m &&& ((1 : UInt16) <<< 8) != 0 then .none else f.r8
      r9 := if m &&& ((1 : UInt16) <<< 9) != 0 then .none else f.r9
      r10 := f.r10 }

private def afterVFile (op : IrOpView) (f : VFile) : VFile :=
  match op with
  | .alu64Imm .mov d i => f.put d (.const (Int64.ofInt i.toInt).toUInt64)
  | .alu32Imm .mov d i => f.put d (.const i.toUInt32.toUInt64)
  | .lddw d v => f.put d (.const v)
  | .alu64Reg .mov d s => f.put d (f.get s)
  | .alu64Imm .add d i => f.put d ((f.get d).add i)
  | .frameBump _ | .callImm _ | .callSyscall _ | .callReg _ | .exit => VFile.blank
  | .macroOp .leaImm64 _ _ _ d s _ _ i _ => f.put d ((f.get s).add (Int32.ofUInt32 i))
  | _ => VFile.clearMask op.defRegMask f

private theorem vfile_get_eq (f : VFile) (r : Sbpf.Reg) :
    f.get r = (f.toArray)[r.toNat]?.getD .none := by
  unfold VFile.get VFile.toArray
  rcases h : r.toNat with _|_|_|_|_|_|_|_|_|_|_|n
  all_goals simp [Array.getElem?_eq_none]

private theorem vfile_blank_toArray : VFile.blank.toArray = Array.replicate 11 Val.none := rfl

private theorem vfile_clean_toArray :
    VFile.clean.toArray = (Array.replicate 11 Val.none).set! 10 (.frame 0) := rfl

private theorem vfile_put_toArray (f : VFile) (r : Sbpf.Reg) (v : Val) :
    (f.put r v).toArray =
      if r.toNat < 10 then f.toArray.set! r.toNat v
      else if r.toNat == 10 then Array.replicate 11 Val.none
      else f.toArray := by
  unfold VFile.put VFile.toArray
  rcases h : r.toNat with _|_|_|_|_|_|_|_|_|_|_|n
  all_goals rfl

private theorem vfile_clearMask_toArray (m : UInt16) (f : VFile) :
    (VFile.clearMask m f).toArray =
      if m &&& ((1 : UInt16) <<< 10) != 0 then Array.replicate 11 Val.none
      else (List.range 10).foldl (fun out r =>
        if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) f.toArray := by
  unfold VFile.clearMask
  have hrange : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  by_cases hm0 : (m == 0) = true
  · have hm : m = 0 := beq_iff_eq.mp hm0
    subst hm
    rw [hrange]
    rfl
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases h10 : (m &&& ((1 : UInt16) <<< 10) != 0) = true
    · simp only [h10, ↓reduceIte, vfile_blank_toArray]
    · simp only [h10, Bool.false_eq_true, ↓reduceIte, hrange]
      rcases f with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
      dsimp only [VFile.toArray, List.foldl]
      have s0 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 0 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[if c = true then .none else a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s1 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 1 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, if c = true then .none else a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s2 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 2 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, if c = true then .none else a2, a3, a4, a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s3 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 3 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, if c = true then .none else a3, a4, a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s4 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 4 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, if c = true then .none else a4, a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s5 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 5 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, a4, if c = true then .none else a5, a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s6 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 6 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, a4, a5, if c = true then .none else a6, a7, a8, a9, a10] := by cases c <;> rfl
      have s7 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 7 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, a4, a5, a6, if c = true then .none else a7, a8, a9, a10] := by cases c <;> rfl
      have s8 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 8 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, a4, a5, a6, a7, if c = true then .none else a8, a9, a10] := by cases c <;> rfl
      have s9 (c : Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
          (if c = true then #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].set! 9 .none
           else #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]) =
          #[a0, a1, a2, a3, a4, a5, a6, a7, a8, if c = true then .none else a9, a10] := by cases c <;> rfl
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
      rfl

private theorem afterVFile_toArray (op : IrOpView) (f : VFile) :
    (afterVFile op f).toArray = after op f.toArray := by
  unfold afterVFile after
  dsimp only
  split <;> simp only [vfile_put_toArray, vfile_get_eq, vfile_blank_toArray, vfile_clearMask_toArray]

private def valuesAtGoFast (ir : PackedIrProg) (pc : Nat) : Nat → Nat → VFile → VFile
  | 0, _, _ => VFile.clean
  | f + 1, q, vf =>
    if q == pc then vf else if q > pc then VFile.clean else
    let op := ir.getSlot q
    valuesAtGoFast ir pc f (q + max 1 op.slotStride) (afterVFile op vf)

@[inline] private def vget (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val) (r : Sbpf.Reg) : Val :=
  match r.toNat with
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4
  | 5 => r5 | 6 => r6 | 7 => r7 | 8 => r8 | 9 => r9
  | 10 => r10 | _ => .none

@[inline] private def vputK {α : Type} (r : Sbpf.Reg) (v : Val)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val)
    (k : Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → α) : α :=
  match r.toNat with
  | 0 => k v r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  | 1 => k r0 v r2 r3 r4 r5 r6 r7 r8 r9 r10
  | 2 => k r0 r1 v r3 r4 r5 r6 r7 r8 r9 r10
  | 3 => k r0 r1 r2 v r4 r5 r6 r7 r8 r9 r10
  | 4 => k r0 r1 r2 r3 v r5 r6 r7 r8 r9 r10
  | 5 => k r0 r1 r2 r3 r4 v r6 r7 r8 r9 r10
  | 6 => k r0 r1 r2 r3 r4 r5 v r7 r8 r9 r10
  | 7 => k r0 r1 r2 r3 r4 r5 r6 v r8 r9 r10
  | 8 => k r0 r1 r2 r3 r4 r5 r6 r7 v r9 r10
  | 9 => k r0 r1 r2 r3 r4 r5 r6 r7 r8 v r10
  | 10 => k .none .none .none .none .none .none .none .none .none .none .none
  | _ => k r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10

@[inline] private def vclearMaskK {α : Type} (m : UInt16)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val)
    (k : Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → α) : α :=
  if m == 0 then k r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  else if m &&& ((1 : UInt16) <<< 10) != 0 then
    k .none .none .none .none .none .none .none .none .none .none .none
  else
    k (if m &&& ((1 : UInt16) <<< 0) != 0 then .none else r0)
      (if m &&& ((1 : UInt16) <<< 1) != 0 then .none else r1)
      (if m &&& ((1 : UInt16) <<< 2) != 0 then .none else r2)
      (if m &&& ((1 : UInt16) <<< 3) != 0 then .none else r3)
      (if m &&& ((1 : UInt16) <<< 4) != 0 then .none else r4)
      (if m &&& ((1 : UInt16) <<< 5) != 0 then .none else r5)
      (if m &&& ((1 : UInt16) <<< 6) != 0 then .none else r6)
      (if m &&& ((1 : UInt16) <<< 7) != 0 then .none else r7)
      (if m &&& ((1 : UInt16) <<< 8) != 0 then .none else r8)
      (if m &&& ((1 : UInt16) <<< 9) != 0 then .none else r9)
      r10

@[inline] private def afterVStepK {α : Type} (op : IrOpView)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val)
    (k : Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → α) : α :=
  match op with
  | .alu64Imm .mov d i => vputK d (.const (Int64.ofInt i.toInt).toUInt64) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | .alu32Imm .mov d i => vputK d (.const i.toUInt32.toUInt64) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | .lddw d v => vputK d (.const v) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | .alu64Reg .mov d s => vputK d (vget r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | .alu64Imm .add d i => vputK d ((vget r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 d).add i) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | .frameBump _ | .callImm _ | .callSyscall _ | .callReg _ | .exit =>
    k .none .none .none .none .none .none .none .none .none .none .none
  | .macroOp .leaImm64 _ _ _ d s _ _ i _ =>
    vputK d ((vget r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s).add (Int32.ofUInt32 i)) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k
  | _ => vclearMaskK op.defRegMask r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 k

private theorem vputK_eq {α : Type} (r : Sbpf.Reg) (v : Val)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val) (f : VFile → α) :
    vputK r v r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => f ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩) =
    f ((VFile.mk r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).put r v) := by
  unfold vputK VFile.put VFile.blank
  rcases r.toNat with _|_|_|_|_|_|_|_|_|_|_|_ <;> rfl

private theorem vclearMaskK_eq {α : Type} (m : UInt16)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val) (f : VFile → α) :
    vclearMaskK m r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => f ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩) =
    f (VFile.clearMask m ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩) := by
  unfold vclearMaskK VFile.clearMask VFile.blank
  split
  · rfl
  · split <;> rfl

private theorem afterVStepK_eq {α : Type} (op : IrOpView)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val) (f : VFile → α) :
    afterVStepK op r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => f ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩) =
    f (afterVFile op ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩) := by
  have hget : ∀ s, vget r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 s =
      (VFile.mk r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).get s := fun _ => rfl
  unfold afterVStepK afterVFile
  split
  · exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · rw [hget]; exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · rw [hget]; exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hget]; exact vputK_eq _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f
  · exact vclearMaskK_eq _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 f

private def cleanValuesArray : Array Val :=
  #[.none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .frame 0]

private def valuesAtDirect (ir : PackedIrProg) (pc : Nat) :
    Nat → Nat → Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → Val → Array Val
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => cleanValuesArray
  | f + 1, q, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10 =>
    if q == pc then #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    else if q > pc then cleanValuesArray
    else
      let op := ir.getSlot q
      let q' := q + max 1 op.slotStride
      afterVStepK op r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
        valuesAtDirect ir pc f q' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

private theorem valuesAtDirect_eq (ir : PackedIrProg) (pc : Nat) :
    ∀ (fuel q : Nat) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Val),
      valuesAtDirect ir pc fuel q r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 =
        (valuesAtGoFast ir pc fuel q ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩).toArray
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | f + 1, q, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10 => by
    unfold valuesAtDirect valuesAtGoFast
    split
    · rfl
    · split
      · rfl
      · dsimp only
        have hrec :
            (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
              valuesAtDirect ir pc f (q + max 1 (ir.getSlot q).slotStride) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) =
            (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
              (valuesAtGoFast ir pc f (q + max 1 (ir.getSlot q).slotStride)
                ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩).toArray) := by
          funext a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
          exact valuesAtDirect_eq ir pc f (q + max 1 (ir.getSlot q).slotStride)
            a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        rw [hrec]
        exact afterVStepK_eq (ir.getSlot q) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
          (fun vf => (valuesAtGoFast ir pc f (q + max 1 (ir.getSlot q).slotStride) vf).toArray)

private def valuesAtFast (ir : PackedIrProg) (start pc : Nat) : Array Val :=
  valuesAtDirect ir pc (pc - start + 1) start
    .none .none .none .none .none .none .none .none .none .none (.frame 0)

@[csimp] theorem valuesAt_eq_fast : @valuesAt = @valuesAtFast := by
  funext ir start pc
  unfold valuesAt valuesAtFast
  rw [valuesAtDirect_eq]
  change _ = (valuesAtGoFast ir pc (pc - start + 1) start VFile.clean).toArray
  suffices ∀ (fuel q : Nat) (vf : VFile),
      (valuesAtGoFast ir pc fuel q vf).toArray =
        valuesAt.go ir pc ((Array.replicate 11 Val.none).set! 10 (.frame 0)) fuel q vf.toArray by
    rw [this, vfile_clean_toArray]
  intro fuel
  induction fuel with
  | zero =>
    intro q vf
    unfold valuesAtGoFast valuesAt.go
    exact vfile_clean_toArray
  | succ f ih =>
    intro q vf
    unfold valuesAtGoFast valuesAt.go
    split
    · rfl
    · split
      · exact vfile_clean_toArray
      · dsimp only
        rw [ih, afterVFile_toArray]

#trjitt_verify_axioms valuesAt_eq_fast

end FastFront

def sideOf (frameSize : Nat) (len : Nat) : Val → Side
  | .none => .any
  | .frame o => if len != 0 && -(frameSize : Int) ≤ o && o + (len : Int) ≤ 0 then .frame else .any
  | .const c =>
    let i := c >>> 32
    if 1 ≤ i && i ≤ 3 then .region i.toUInt8 else .any

/-- Two operands proven not to overlap in `[0, len)`. -/
def disjoint (len : Nat) (a b : Val) (x y : Side) : Bool :=
  match a, b, x, y with
  | .frame o, .frame p, .frame, .frame => o + (len : Int) ≤ p || p + (len : Int) ≤ o
  | _, _, .frame, .region i | _, _, .region i, .frame => i != 2
  | _, _, .region i, .region j => i != j
  | _, _, _, _ => false

/-- Constant lengths that receive specialized straight-line/unrolled code. -/
def ownLen (k : Kind) (n : UInt64) : Bool :=
  match k with
  | .copy | .move => 8 ≤ n && n < 2750
  | .set => 16 ≤ n && n < 2750
  | .cmp => 16 ≤ n && n ≤ 64 && n % 16 == 0

/-- Wrapper kind and callee slot if slot `pc` is a specializable direct call to a memory wrapper. -/
def kindAt (ir : PackedIrProg) (pc : Nat) : Option (Kind × UInt32) :=
  match ir.getSlot pc with
  | .callImm t =>
    if ir.version.manualStackFrameBump || ir.cfg.enableStackFrameGaps ||
        ir.cfg.stackFrameSize != 4096 || ir.cfg.maxCallDepth < 1 || ir.cfg.maxCallDepth > 128 then
      none
    else
      (shapeAt ir t.toNat).map fun k => (k, t)
  | _ => none

/-- Compute the shared-routine key for a direct call at `pc` inside the block starting at `start`. -/
def callAt (ir : PackedIrProg) (start pc : Nat) : Option Key :=
  match kindAt ir pc with
  | none => none
  | some (k, t) =>
    let vs := valuesAt ir start pc
    let v1 := vs[1]!
    let v2 := vs[2]!
    let whole : Key := ⟨k, 0, .any, .any, 0, false, t⟩
    match vs[3]! with
    | .const n =>
      if !ownLen k n then some whole else
      let a := sideOf 4096 n.toNat v1
      let b := sideOf 4096 n.toNat v2
      match k, v2 with
      | .set, .const c => if c < 256 then some ⟨k, n.toUInt32, a, .any, c.toUInt8, true, t⟩ else some whole
      | .set, _ => some whole
      | .cmp, _ => some ⟨k, n.toUInt32, a, b, 0, true, t⟩
      | _, _ => some ⟨k, n.toUInt32, a, b, 0, disjoint n.toNat v1 v2 a b, t⟩
    | _ => some whole

/-! ## 3. Native x86-64 Routines (`r15 = cu` ABI)

On entry (`CALL stub`):
- `[rsp + 0]` = return IP into caller block;
- `[rsp + 16]` = `ctx`; `[rsp + 40]` = caller `r10`; `[rsp + 48]` = `call_depth`; `[rsp + 56]` = `entry_rsp`.
- `rcx` = caller `pc` (must survive untouched until `depth` passes);
- `r15` = remaining CU after caller's `.callImm` (must survive untouched until we commit);
- Guest `r0..r9` in `rbx, rdi, rsi, r8..r14`; `rbp` = `x64FrameTop`.
- Free scratch: `rax`, `rdx`, `xmm0..xmm7` (and `rcx` after `depth`, `rbx` after all checks pass). -/

def lOut : Nat := 90

/-- `CMP qword [rsp + d], imm8` (`d < 128`, `i < 128`). -/
def cmpRsp8 (d i : UInt8) : List Byte := [0x48#8, 0x83#8, 0x7C#8, 0x24#8, d.toBitVec, i.toBitVec]
/-- `PCMPEQB a, b`, `PAND a, b`, `PMOVMSKB eax, a`, `PUNPCKLQDQ a, b`, `XORPS a, b` for `xmm0..xmm7`. -/
def pcmpeqb (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0x74#8, modrmByte 3 a.val b.val]
def pand (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0xDB#8, modrmByte 3 a.val b.val]
def pmovmskb (a : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0xD7#8, modrmByte 3 0 a.val]
def punpcklqdq (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0x6C#8, modrmByte 3 a.val b.val]
def xorps (a b : Fin 8) : List Byte := [0x0F#8, 0x57#8, modrmByte 3 a.val b.val]

/-- Host-leave gate: without `TRJITT_HOST_ANSWER_MEM` (`ctx.halt_pc == -2`), jump to `lOut`. -/
def gate : List Asm := [
  .ins (mov64rm rdx rsp 16), .ins cmpMemLeave, .jcc .ne lOut]

/-- Call-depth guard: caller may go one frame deeper (`call_depth < maxCallDepth - 1`). -/
def depth (deepest : UInt8) : List Asm := [.ins (cmpRsp8 48 deepest), .jcc .ae lOut]

/-- Budget guard: from 0 up to `units` left the real wrapper runs and stops where it should. The test has no sign:
    below 0 it passes, and the next exit or test of the meter ends the run without units. -/
def budget (units : Nat) : List Asm := [.ins (alu64ri32 .cmp r15 (Int32.ofNat units)), .jcc .b lOut]

/-- Alignment check for `memcmp`'s result word `[r10 + 4092]`: `(r10 & 3) == 0`. -/
def cmpAlign : List Asm := [.ins (mov64rm rax rsp 40), .ins (test64ri32 rax 3), .jcc .ne lOut]

def tblOf (store : Bool) : Int32 := if store then 136 else 56

/-- Single 16-bit guess-way probe at `disp` (`0x118` for `row0`, `0x11A` for `row1`). -/
def findExtWay (va out : X64Reg) (store : Bool) (n : Int32) (disp : Int32)
    (lHere lMissWay lBack : Nat) : List Asm :=
  [.lbl lHere, .ins (mov64rr out va), .ins (shift64imm .shr out guessShift),
   .ins (alu32ri32 .and out guessMask), .ins (add64rm out rsp 16),
   .ins (movzx16rm rax out disp), .ins (mov64rm out rsp 16),
   .ins (cmp64rm rax out ctxOffExtRegionsCount), .jcc .ae lMissWay,
   .ins (shift64imm .shl rax 5), .ins (add64rm rax out ctxOffExtRegionsPtr),
   .ins (mov64rr out va), .ins (sub64rm out rax 0), .jcc .b lMissWay,
   .ins (alu64ri32 .add out n), .ins (cmp64rm out rax 8), .jcc .a lMissWay] ++
  (if store then
     [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3), .ins (alu32ri32 .cmp out 1),
      .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)]
   else [.ins (alu64ri32 .sub out n)]) ++
  [.ins (add64rm out rax 16), .jmp lBack]

/-- Resolve `[va, va + n)` into host pointer `out`, else branch to `lOut`. Clobbers `rax` and `out`. -/
def find (va out : X64Reg) (s : Side) (store : Bool) (n : Int32) (l : Nat) : List Asm × List Asm :=
  let tbl := tblOf store
  match s with
  | .frame =>
    -- Always read `roWinTbl[2].base` (`56 + 32 = 88`), which holds `stack_ptr - 0x200000000`
    -- even if a host left `stack_wptr == NULL` with `stack_wlen == 0`.
    ([.ins (mov64rm out rsp 56), .ins (mov64rm out out 88), .ins (alu64rr .add out va)], [])
  | .region i =>
    let e := tbl + 16 * Int32.ofNat i.toNat
    ([.ins (mov64rm out rsp 56), .ins (mov32rr rax va), .ins (alu64ri32 .add rax n),
      .ins (cmp64rm rax out (e + 8)), .jcc .a lOut,
      .ins (mov64rm out out e), .ins (alu64rr .add out va)], [])
  | .any =>
    -- Row 4 covers the flat input prefix. Check the full span against the
    -- selected read or write row before trying the external regions.
    ([.ins (mov64rr out va), .ins (shift64imm .shr out 32), .ins (alu32ri32 .cmp out 4),
      .jcc .a lOut,
      .ins (shift32imm .shl out 4), .ins (add64rm out rsp 56),
      .ins (mov32rr rax va), .ins (alu64ri32 .add rax n), .ins (cmp64rm rax out (tbl + 8)),
      .jcc .a l, .ins (mov64rm out out tbl), .ins (alu64rr .add out va), .lbl (l + 1)],
     -- A flat miss still needs a checked external mapping to succeed.
     findExtWay va out store n ctxOffRegionGuess l (l + 20) (l + 1) ++
     findExtWay va out store n ctxOffRegionGuessHi (l + 20) lOut (l + 1))

/-- Branch to `lOut` if `[r1, r1 + n)` and `[r2, r2 + n)` overlap. -/
def overlap (n : Int32) : List Asm := [
  .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi),
  .ins (alu64ri32 .add rax (n - 1)), .ins (alu64ri32 .cmp rax (2 * n - 2)), .jcc .be lOut]

/-- Offsets of `w`-byte chunks covering `[0, n)`, with the final chunk flush with `n`. -/
def pieces (w n : Nat) : List Nat :=
  (List.range (n / w)).map (· * w) ++ (if n % w == 0 then [] else [n - w])

def xmm (i : Nat) : Fin 8 := Fin.ofNat 8 i

/-- Load up to 8 16-byte chunks into `xmm0..xmm7` before storing them. -/
def movePieces : Nat → List Nat → List Asm
  | 0, _ => []
  | f + 1, ps =>
    if ps.isEmpty then [] else
    let now := (ps.take 8).zipIdx
    now.map (fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))) ++
    now.map (fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i))) ++
    movePieces f (ps.drop 8)

/-- Copy `n` bytes (`8 ≤ n < 2750`) from `rcx` to `rdx`. -/
def moveBody (n : Nat) : List Asm :=
  if n < 16 then
    if n == 8 then [.ins (mov64rm rax rcx 0), .ins (mov64mr rdx 0 rax)]
    else [.ins (mov64rm rax rcx 0), .ins (mov64rm rbx rcx (Int32.ofNat (n - 8))),
          .ins (mov64mr rdx 0 rax), .ins (mov64mr rdx (Int32.ofNat (n - 8)) rbx)]
  else if n ≤ 256 then movePieces 3 (pieces 16 n)
  else
    [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60] ++ movePieces 1 (pieces 16 64) ++
    [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
     .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
    (let r := n % 64
     if r == 0 then []
     else if r < 16 then
       [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))),
        .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
     else movePieces 1 (pieces 16 r))

/-- Fill `n` bytes (`16 ≤ n < 2750`) at `rdx` with constant byte `c`. -/
def setBody (n : Nat) (c : UInt8) : List Asm :=
  let st (d : Int) : Asm := .ins (movupsMr rdx (Int32.ofInt d) 0)
  (if c == 0 then [.ins (xorps 0 0)]
   else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
         .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) ++
  (if n ≤ 256 then (pieces 16 n).map fun (d : Nat) => st (d : Int)
   else
    [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60, st 0, st 16, st 32, st 48,
     .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
    (let r := n % 64
     if r == 0 then []
     else if r < 16 then [st ((r : Int) - 16)]
     else (pieces 16 r).map fun (d : Nat) => st (d : Int)))

/-- Debit `units`, set `r0 := r1`, and return to caller block. -/
def doneDst (units : Nat) : List Asm :=
  [.ins (alu64ri32 .sub r15 (Int32.ofNat units)), .ins (mov64rr rbx rdi), .ins ret]

/-- Zero the `memcmp` result word `[r10 + 4092]` before reading operands (matches wrapper semantics
    when an operand aliases that word). -/
def clearCmp (res : Int32) : Asm := .ins (mov32mi rbp res 0)

/-- Commit `memcmp`: mark host-stack depth watermark (`own_stack`), debit 18 CU, set `r0` and
    `r4 := r10 + 4092`, and return. -/
def doneCmp (result : List Byte) : List Asm := [
  .ins (mov64mr rsp (-96) rsp), .ins (alu64ri32 .sub r15 18), .ins result,
  .ins (mov64rm r9 rsp 40), .ins (alu64ri32 .add r9 4092), .ins ret]

/-- Store non-zero `eax` result to `[rbp + res]` and finish `memcmp`. -/
def storeCmp (res : Int32) : List Asm := .ins (mov32mr rbp res rax) :: doneCmp (movsxd rbx rax)

/-- Compare `n` bytes (`16 ≤ n ≤ 64`, `16 ∣ n`) at `rdx` and `rcx`: fast 8-byte pre-check
    followed by SSE2 `PCMPEQB`/`PAND`/`PMOVMSKB`, falling to exact byte-diff scan on mismatch. -/
def cmpBody (n : Nat) (res : Int32) : List Asm × List Asm :=
  let ps := pieces 16 (min n 64)
  let one (i d : Nat) : List Asm :=
    [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
     .ins (movupsRm 7 rcx (Int32.ofNat d)),
     .ins (pcmpeqb (xmm (i + 1)) 7)] ++
    (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])
  ([clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ++
   (ps.zipIdx.map fun (d, i) => one i d).flatten ++
   [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] ++
   doneCmp (mov64rr rbx rax),
   [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
    .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70,
    .lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
    .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
    .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
   storeCmp res)

/-- Variable-length (`len = 0`, runtime length in `r3` = `r8`) routines reusing `X64MemRoutine`. -/
def wholeCode (k : Kind) (deepest : UInt8) (res : Int32) (load store : UInt32) : List Asm :=
  let enter' : List Asm := [
    .ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
    frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]
  let undo : List Asm := [
    .lbl lMiss, .ins (movqGprFromXmmBytes rcx 1), .ins (movqGprFromXmmBytes rbx 2),
    .ins (pop64 rax), .jmp lOut]
  let pop : Asm := .ins (alu64ri32 .add rsp 8)
  gate ++ depth deepest ++ budget k.units ++
  (match k with | .cmp => cmpAlign | _ => []) ++
  enter' ++
  match k with
  | .copy | .move =>
    [.ins (test64rr r8 r8), .jcc .e lMiss,
     .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss,
     .ins (mov64rr rax rsi), .ins (alu64rr .sub rax rdi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss] ++
    look rdi rdx 136 20 21 ++ look rsi rbx 56 22 23 ++ copyMove ++
    [.lbl lDone, pop] ++ doneDst k.units ++
    viaExt rdi rdx store 20 21 ++ viaExt rsi rbx load 22 23 ++ undo
  | .set =>
    [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ++ look rdi rdx 136 28 29 ++ setFill ++
    [.lbl lDone, pop, .ins (alu32ri32 .and rsi 255)] ++ doneDst k.units ++
    viaExt rdi rdx store 28 29 ++ undo
  | .cmp =>
    [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ++
    look rdi rdx 56 24 25 ++ look rsi rbx 56 26 27 ++ clearCmp res :: cmpDiff ++
    [pop] ++ storeCmp res ++ viaExt rdi rdx load 24 25 ++ viaExt rsi rbx load 26 27 ++ undo

/-- Full routine assembly up to `lOut`. -/
def code (k : Key) (deepest : UInt8) (bias : Nat) (load store : UInt32) : List Asm :=
  let res : Int32 := Int32.ofNat (4092 + bias)
  let n := k.len.toNat
  let i32 := Int32.ofNat n
  if n == 0 then wholeCode k.kind deepest res load store else
  match k.kind with
  | .copy | .move =>
    let d := find rdi rdx k.dst true i32 80
    let s := find rsi rcx k.src false i32 82
    gate ++ depth deepest ++ budget k.kind.units ++
      (if k.apart then [] else overlap i32) ++ d.1 ++ s.1 ++ moveBody n ++ doneDst k.kind.units ++ d.2 ++ s.2
  | .set =>
    let d := find rdi rdx k.dst true i32 80
    gate ++ depth deepest ++ budget k.kind.units ++ d.1 ++ setBody n k.fill ++ doneDst k.kind.units ++ d.2
  | .cmp =>
    let d := find rdi rdx k.dst false i32 80
    let s := find rsi rcx k.src false i32 82
    let c := cmpBody n res
    gate ++ depth deepest ++ budget k.kind.units ++ cmpAlign ++ d.1 ++ s.1 ++ c.1 ++ c.2 ++ d.2 ++ s.2

/-- Resolved items of the routine for `k`, ending in `jmp pro`. -/
def memCallItems (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) : List Item :=
  let cs := code k deepest bias load store ++ [.lbl lOut]
  resolve (labelAt · 0 cs) 0 cs ++ [.rel [0xE9#8] pro]

/-- Emit the routine for `k` into `b`; `pro` is the prologue target of `k.callee`. -/
def emit (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) : CodeBuf :=
  let cs := code k deepest bias 0 1 ++ [.lbl lOut]
  let b := (resolve (labelAt · 0 cs) 0 cs).foldl (emitPiece load store) b
  (emitX64List b [0xE9#8]).emitRel32Fixup pro fixupKindRel32

/-! ## 4. Flat Unboxed `@[csimp]` Accelerators (`shapeAt`, `valuesAt`, `emit`) -/

section FastMemCall

/-! ### 4.3 Linear `O(|cs|)` 128-Label Table (`Array Nat`, `0` = unset, `k + 1` = `k`) + Direct `CodeBuf` Emitter (`emit_eq_fast`) -/

private def scanLabels : Nat → List Asm → Array Nat → Nat × Array Nat
  | k, [], tbl => (k, tbl)
  | k, .lbl m :: cs, tbl =>
    let tbl' :=
      if m < tbl.size then
        if tbl.getD m 0 == 0 then tbl.set! m (k + 1) else tbl
      else tbl
    scanLabels k cs tbl'
  | k, c :: cs, tbl => scanLabels (k + c.len) cs tbl

private theorem scanLabels_size (k : Nat) (cs : List Asm) (tbl : Array Nat) :
    (scanLabels k cs tbl).2.size = tbl.size := by
  induction cs generalizing k tbl with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [scanLabels]
    all_goals try exact ih _ _
    split
    · split
      · rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      · exact ih _ _
    · exact ih _ _

private theorem getD_set_ne (tbl : Array Nat) (m l v : Nat)
    (_hm : m < tbl.size) (hl : l < tbl.size) (hne : m ≠ l) :
    (tbl.set! m v).getD l 0 = tbl.getD l 0 := by
  have hs : l < (tbl.setIfInBounds m v).size := by rw [Array.size_setIfInBounds]; exact hl
  simp only [Array.getD, Array.set!_eq_setIfInBounds, hs, hl, ↓reduceDIte]
  change (tbl.setIfInBounds m v)[l]'hs = tbl[l]'hl
  exact Array.getElem_setIfInBounds_ne hl hne

private theorem getD_set_self (tbl : Array Nat) (m v : Nat)
    (hm : m < tbl.size) :
    (tbl.set! m v).getD m 0 = v := by
  have hs : m < (tbl.setIfInBounds m v).size := by rw [Array.size_setIfInBounds]; exact hm
  simp only [Array.getD, Array.set!_eq_setIfInBounds, hs, ↓reduceDIte]
  change (tbl.setIfInBounds m v)[m]'hs = v
  exact Array.getElem_setIfInBounds_self hs

private theorem scanLabels_keep_pos (k : Nat) (cs : List Asm) (tbl : Array Nat)
    {l v : Nat} (hl : l < tbl.size) (hv : tbl.getD l 0 = v + 1) :
    (scanLabels k cs tbl).2.getD l 0 = v + 1 := by
  induction cs generalizing k tbl with
  | nil => exact hv
  | cons c cs ih =>
    cases c with
    | lbl m =>
      dsimp only [scanLabels]
      by_cases hm : m < tbl.size
      · simp only [hm, ↓reduceIte]
        by_cases htm : (tbl.getD m 0 == 0) = true
        · simp only [htm, ↓reduceIte]
          have hm0 : tbl.getD m 0 = 0 := beq_iff_eq.mp htm
          have hne : m ≠ l := fun e => by subst e; rw [hv] at hm0; cases hm0
          have hl' : l < (tbl.set! m (k + 1)).size := by
            rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hl
          have hv' : (tbl.set! m (k + 1)).getD l 0 = v + 1 := by
            rw [getD_set_ne tbl m l (k + 1) hm hl hne]; exact hv
          exact ih k (tbl.set! m (k + 1)) hl' hv'
        · simp only [htm, Bool.false_eq_true, ↓reduceIte]
          exact ih k tbl hl hv
      · simp only [hm, ↓reduceIte]
        exact ih k tbl hl hv
    | _ => exact ih _ tbl hl hv

private theorem scanLabels_zero_eq (k : Nat) (cs : List Asm) (tbl : Array Nat)
    {l : Nat} (hl : l < tbl.size) (hn : tbl.getD l 0 = 0) :
    (let v := (scanLabels k cs tbl).2.getD l 0
     if v == 0 then (scanLabels k cs tbl).1 else v - 1) =
      labelAt l k cs := by
  induction cs generalizing k tbl with
  | nil =>
    dsimp only [scanLabels, labelAt]
    rw [hn]; rfl
  | cons c cs ih =>
    cases c with
    | lbl m =>
      dsimp only [scanLabels, labelAt]
      by_cases hml : m = l
      · subst hml
        have hbn : (tbl.getD m 0 == 0) = true := beq_iff_eq.mpr hn
        simp only [hl, hbn, ↓reduceIte]
        have hl' : m < (tbl.set! m (k + 1)).size := by
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hl
        have hv' : (tbl.set! m (k + 1)).getD m 0 = k + 1 := getD_set_self tbl m (k + 1) hl
        rw [scanLabels_keep_pos k cs (tbl.set! m (k + 1)) hl' hv']
        simp
      · simp only [hml, ↓reduceIte]
        by_cases hm : m < tbl.size
        · simp only [hm, ↓reduceIte]
          by_cases htm : (tbl.getD m 0 == 0) = true
          · simp only [htm, ↓reduceIte]
            have hl' : l < (tbl.set! m (k + 1)).size := by
              rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hl
            have hn' : (tbl.set! m (k + 1)).getD l 0 = 0 := by
              rw [getD_set_ne tbl m l (k + 1) hm hl hml]; exact hn
            exact ih k (tbl.set! m (k + 1)) hl' hn'
          · simp only [htm, Bool.false_eq_true, ↓reduceIte]
            exact ih k tbl hl hn
        · simp only [hm, ↓reduceIte]
          exact ih k tbl hl hn
    | _ => exact ih _ tbl hl hn

private def emitAsmDirect (L : Nat → Nat) (load store : UInt32) :
    Nat → List Asm → CodeBuf → CodeBuf
  | _, [], b => b
  | k, .ins bs :: cs, b => emitAsmDirect L load store (k + bs.length) cs (emitX64List b bs)
  | k, .jcc cc l :: cs, b => emitAsmDirect L load store (k + 6) cs (emitJccRel32 b cc (toward (k + 6) (L l)))
  | k, .jmp l :: cs, b => emitAsmDirect L load store (k + 5) cs (emitJmpRel32 b (toward (k + 5) (L l)))
  | k, .lbl _ :: cs, b => emitAsmDirect L load store k cs b
  | k, .call t :: cs, b =>
    emitAsmDirect L load store (k + 5) cs ((b.emitU8 0xE8).emitRel32Fixup (aim load store t) fixupKindRel32)

private theorem emitJccRel32_eq_list (b : CodeBuf) (cc : X64Cond) (d : Int32) :
    emitJccRel32 b cc d = emitX64List b (jccRel32 cc d) := by
  have hb : (emitJccRel32 b cc d).bytes = (emitX64List b (jccRel32 cc d)).bytes := by
    rw [emitJccRel32_bytes, emitX64List_bytes]
  rcases b with ⟨bytes, pcs, fx⟩
  dsimp only [emitJccRel32, emitX64List, CodeBuf.withBytes] at hb ⊢
  rw [hb]

private theorem emitJmpRel32_eq_list (b : CodeBuf) (d : Int32) :
    emitJmpRel32 b d = emitX64List b (jmpRel32 d) := by
  have hb : (emitJmpRel32 b d).bytes = (emitX64List b (jmpRel32 d)).bytes := by
    rw [emitJmpRel32_bytes, emitX64List_bytes]
  rcases b with ⟨bytes, pcs, fx⟩
  dsimp only [emitJmpRel32, emitX64List, CodeBuf.withBytes] at hb ⊢
  rw [hb]

private theorem emitAsmDirect_eq (L : Nat → Nat) (load store : UInt32) (k : Nat)
    (cs : List Asm) (b : CodeBuf) :
    emitAsmDirect L load store k cs b = (resolve L k cs).foldl (emitPiece load store) b := by
  induction cs generalizing k b with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | ins bs => exact ih (k + bs.length) (emitX64List b bs)
    | jcc cc l =>
      dsimp only [emitAsmDirect, resolve, List.foldl, emitPiece]
      rw [emitJccRel32_eq_list, ih]
    | jmp l =>
      dsimp only [emitAsmDirect, resolve, List.foldl, emitPiece]
      rw [emitJmpRel32_eq_list, ih]
    | lbl _ => exact ih k b
    | call t =>
      dsimp only [emitAsmDirect, resolve, List.foldl, emitPiece]
      have he8 : b.emitU8 0xE8 = emitX64List b [0xE8#8] := by rcases b; rfl
      rw [he8, ih]

private def emitFast (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat)
    (load store pro : UInt32) : CodeBuf :=
  let cs := code k deepest bias 0 1 ++ [.lbl lOut]
  let initTbl := Array.replicate (128 + (b.bytes.size &&& 0)) (0 : Nat)
  let (endK, tbl) := scanLabels 0 cs initTbl
  let L : Nat → Nat := fun l =>
    if l < tbl.size then
      let v := tbl.getD l 0
      if v == 0 then endK else v - 1
    else labelAt l 0 cs
  let b := emitAsmDirect L load store 0 cs b
  (b.emitU8 0xE9).emitRel32Fixup pro fixupKindRel32

@[csimp] theorem emit_eq_fast : @emit = @emitFast := by
  funext b k deepest bias load store pro
  unfold emit emitFast
  dsimp only
  let cs := code k deepest bias 0 1 ++ [.lbl lOut]
  let initTbl := Array.replicate (128 + (b.bytes.size &&& 0)) (0 : Nat)
  have hL : (fun l => if l < (scanLabels 0 cs initTbl).2.size then
      (let v := (scanLabels 0 cs initTbl).2.getD l 0
       if v == 0 then (scanLabels 0 cs initTbl).1 else v - 1) else labelAt l 0 cs) =
      (labelAt · 0 cs) := by
    funext l
    by_cases hl : l < initTbl.size
    · have hl' : l < (scanLabels 0 cs initTbl).2.size := by rw [scanLabels_size]; exact hl
      simp only [hl', ↓reduceIte]
      have hn : initTbl.getD l 0 = 0 := by simp [Array.getD, hl, initTbl]
      exact scanLabels_zero_eq 0 cs initTbl hl hn
    · have hl' : ¬ (l < (scanLabels 0 cs initTbl).2.size) := by rw [scanLabels_size]; exact hl
      simp only [hl', ↓reduceIte]
  change (let b1 := (resolve (labelAt · 0 cs) 0 cs).foldl (emitPiece load store) b
          (emitX64List b1 [0xE9#8]).emitRel32Fixup pro fixupKindRel32) =
         (let b1 := emitAsmDirect _ load store 0 cs b
          (b1.emitU8 0xE9).emitRel32Fixup pro fixupKindRel32)
  rw [hL, emitAsmDirect_eq]
  dsimp only
  have he9 : ∀ x : CodeBuf, emitX64List x [0xE9#8] = x.emitU8 0xE9 := fun ⟨_, _, _⟩ => rfl
  rw [he9]

#trjitt_verify_axioms emit_eq_fast

end FastMemCall

end Trjitt.Backend.X64MemCall
