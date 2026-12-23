import Trjitt.Backend.MachPlan
import Trjitt.Backend.OpHeads

/-!
# Blocks and slices of `buildMachPlan`

`buildMachPlan` cuts the direct layout into blocks and each block into slices. This file
proves the shape both planners downstream rely on: the slices of a block follow one another
on operation boundaries from the block's first slot to its last, each records the compute
units charged before it, the blocks are ordered and disjoint, and the blocks the x86-64
layout iterates (`X64Stream.ofPlan`) carry the same bounds and the same slices.
-/

namespace Trjitt.Backend.MachPlanSliceProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend

/-! ## 1. Operation boundaries -/

export Trjitt.Backend.Reach (Strides)

/-- Slice `si` of a block. A block without slices is one plain slice. -/
def sliceOf (blk : MachBlock) (si : Nat) : MachSlice :=
  if blk.slices.isEmpty then
    { startPc := blk.startPc, endPc := blk.endPc, cuConsumedBefore := 0, sliceCu := blk.blockMaxCu,
      kind := SliceKind.plain }
  else blk.slices[si]!

/-- The slices of a block start and end on operation boundaries and follow one another. -/
structure SlicesChained (ir : PackedIrProg) (blk : MachBlock) : Prop where
  aligned : ∀ si, si < max 1 blk.slices.size →
    Strides ir (sliceOf blk si).startPc.toNat (sliceOf blk si).endPc.toNat
  chained : ∀ si, si + 1 < blk.slices.size →
    (sliceOf blk si).endPc = (sliceOf blk (si + 1)).startPc

/-- Whole operations lead from slot `a` to slot `b`, each starting below `ep`, and their
    worst-case compute-unit costs add up to `n`. -/
inductive CuRun (ir : PackedIrProg) (ep : Nat) : Nat → Nat → Nat → Prop
  | refl (a : Nat) : CuRun ir ep a a 0
  | step {a b n : Nat} : a < ep → CuRun ir ep (a + (ir.getSlot a).slotStride) b n →
      CuRun ir ep a b ((ir.getSlot a).maxCu + n)

theorem CuRun.strides {ir : PackedIrProg} {ep a b n : Nat} (h : CuRun ir ep a b n) :
    Strides ir a b := by
  induction h with
  | refl => exact .refl _
  | step _ _ ih => exact .step ih

theorem CuRun.le {ir : PackedIrProg} {ep a b n : Nat} (h : CuRun ir ep a b n) : a ≤ b :=
  h.strides.le

theorem CuRun.trans {ir : PackedIrProg} {ep a b c n m : Nat} (h1 : CuRun ir ep a b n)
    (h2 : CuRun ir ep b c m) : CuRun ir ep a c (n + m) := by
  induction h1 with
  | refl => rw [Nat.zero_add]; exact h2
  | step hlt _ ih => rw [Nat.add_assoc]; exact .step hlt (ih h2)

theorem CuRun.unique {ir : PackedIrProg} {ep a b n m : Nat} (h1 : CuRun ir ep a b n)
    (h2 : CuRun ir ep a b m) : n = m := by
  induction h1 generalizing m with
  | refl a =>
    cases h2 with
    | refl => rfl
    | step _ h =>
      have h1 := h.le
      have h2 := (ir.getSlot a).slotStride_pos
      omega
  | @step a b n _ h ih =>
    cases h2 with
    | refl =>
      have h1 := h.le
      have h2 := (ir.getSlot a).slotStride_pos
      omega
    | step _ h' => rw [ih h']

/-- A run of operations that start below an operation boundary `ep` ends at or before it. -/
theorem CuRun.end_le {ir : PackedIrProg} {ep a b n : Nat} (h : CuRun ir ep a b n)
    (hal : Strides ir a ep) : b ≤ ep := by
  induction h with
  | refl => exact hal.le
  | @step a b n hlt _ ih =>
    cases hal with
    | refl => omega
    | step hal => exact ih hal

/-! ## 2. The raw slot metadata the planner reads is the metadata of the decoded operation -/

theorem rawLoAt_eq (ir : PackedIrProg) (pc : Nat) : rawLoAt ir pc = (ir.getSlotRaw pc).1 := by
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold rawLoAt PackedIrProg.getSlotRawFast
  dsimp only
  split <;> rfl

theorem machSlotTag_eq_raw (ir : PackedIrProg) (pc : Nat) :
    machSlotTag ir pc = IrOpView.byte0 (rawLoAt ir pc) := by
  rw [rawLoAt_eq]
  rfl

theorem tag_cases (t : UInt8) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨
    t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ 29 ≤ t := by
  have all : ∀ n : Fin 256,
      UInt8.ofNat n.val = 0 ∨ UInt8.ofNat n.val = 1 ∨ UInt8.ofNat n.val = 2 ∨
      UInt8.ofNat n.val = 3 ∨ UInt8.ofNat n.val = 4 ∨ UInt8.ofNat n.val = 5 ∨
      UInt8.ofNat n.val = 6 ∨ UInt8.ofNat n.val = 7 ∨ UInt8.ofNat n.val = 8 ∨
      UInt8.ofNat n.val = 9 ∨ UInt8.ofNat n.val = 10 ∨ UInt8.ofNat n.val = 11 ∨
      UInt8.ofNat n.val = 12 ∨ UInt8.ofNat n.val = 13 ∨ UInt8.ofNat n.val = 14 ∨
      UInt8.ofNat n.val = 15 ∨ UInt8.ofNat n.val = 16 ∨ UInt8.ofNat n.val = 17 ∨
      UInt8.ofNat n.val = 18 ∨ UInt8.ofNat n.val = 19 ∨ UInt8.ofNat n.val = 20 ∨
      UInt8.ofNat n.val = 21 ∨ UInt8.ofNat n.val = 22 ∨ UInt8.ofNat n.val = 23 ∨
      UInt8.ofNat n.val = 24 ∨ UInt8.ofNat n.val = 25 ∨ UInt8.ofNat n.val = 26 ∨
      UInt8.ofNat n.val = 27 ∨ UInt8.ofNat n.val = 28 ∨ 29 ≤ UInt8.ofNat n.val := by
    decide +kernel
  have h := all ⟨t.toNat, t.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at h
  exact h

theorem tag_ge_29 {t : UInt8} (h : 29 ≤ t) :
    (t == 6) = false ∧ (t == 19) = false ∧ (t == 28) = false ∧
    (t == 24) = false ∧ (t == 25) = false ∧ (t == 26) = false ∧ (t == 27) = false := by
  have all : ∀ n : Fin 256, 29 ≤ UInt8.ofNat n.val →
      (UInt8.ofNat n.val == 6) = false ∧
      (UInt8.ofNat n.val == 19) = false ∧ (UInt8.ofNat n.val == 28) = false ∧
      (UInt8.ofNat n.val == 24) = false ∧ (UInt8.ofNat n.val == 25) = false ∧
      (UInt8.ofNat n.val == 26) = false ∧ (UInt8.ofNat n.val == 27) = false := by
    decide +kernel
  have h' := all ⟨t.toNat, t.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at h'
  exact h' h

theorem decodeSlot_macro (lo hi : UInt64) (h : 29 ≤ IrOpView.byte0 lo) :
    IrOpView.decodeSlot lo hi =
      .macroOp (MacroKind.ofU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo)
        (IrOpView.byte3 lo &&& 0x0F) (IrOpView.byte3 lo >>> 4)
        (IrOpView.half2 lo).toUInt8 (IrOpView.half2 lo >>> 8).toUInt8
        (IrOpView.half3 lo).toUInt8 (IrOpView.half3 lo >>> 8).toUInt8
        (IrOpView.word0 hi) (IrOpView.word1 hi) := by
  unfold IrOpView.decodeSlot
  split <;> first
    | rfl
    | (rename_i heq; rw [heq] at h; exact absurd h (by decide))

/-- `rawStrideOf` and `rawMaxCuOf` read the stride and the cost of the decoded operation. -/
theorem decodeSlot_meta (lo hi : UInt64) :
    rawStrideOf lo = (IrOpView.decodeSlot lo hi).slotStride ∧
    rawMaxCuOf lo = (IrOpView.decodeSlot lo hi).maxCu := by
  rcases tag_cases (IrOpView.byte0 lo) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    obtain ⟨h1, h2, h3, _⟩ := tag_ge_29 h
    rw [decodeSlot_macro lo hi h]
    unfold rawStrideOf rawMaxCuOf
    simp only [h1, h2, h3, h, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  all_goals
    unfold rawStrideOf rawMaxCuOf IrOpView.decodeSlot
    simp only [h]
    exact ⟨rfl, rfl⟩

theorem rawStrideOf_eq (ir : PackedIrProg) (pc : Nat) :
    rawStrideOf (rawLoAt ir pc) = (ir.getSlot pc).slotStride := by
  rw [rawLoAt_eq]
  exact (decodeSlot_meta _ _).1

theorem rawMaxCuOf_eq (ir : PackedIrProg) (pc : Nat) :
    rawMaxCuOf (rawLoAt ir pc) = (ir.getSlot pc).maxCu := by
  rw [rawLoAt_eq]
  exact (decodeSlot_meta _ _).2

/-! ## 3. One slice -/

theorem toUInt32_add (a b : Nat) : (a + b).toUInt32 = a.toUInt32 + b.toUInt32 :=
  UInt32.eq_of_toBitVec_eq (BitVec.ofNat_add a b)

theorem u32_add_assoc (a b c : UInt32) : (a + b) + c = a + (b + c) :=
  UInt32.eq_of_toBitVec_eq (BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec)

theorem u32_add_zero (x : UInt32) : x + (0 : Nat).toUInt32 = x :=
  UInt32.eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)

theorem unpack_hi (a b : UInt32) : (((a.toUInt64 <<< 32) ||| b.toUInt64) >>> 32).toUInt32 = a := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h1 : a.toNat <<< 32 % 18446744073709551616 = a.toNat <<< 32 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have h2 : a.toNat <<< 32 ||| b.toNat = a.toNat <<< 32 + b.toNat :=
    (Nat.shiftLeft_add_eq_or_of_lt hb _).symm
  apply UInt32.eq_of_toBitVec_eq
  simp
  ext
  simp
  rw [h1, h2, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem unpack_lo (a b : UInt32) : ((a.toUInt64 <<< 32) ||| b.toUInt64).toUInt32 = b := by
  apply UInt32.eq_of_toBitVec_eq
  simp

theorem toNat_toUInt32_of_lt {j : Nat} {e : UInt32} (h : j < e.toNat) : j.toUInt32.toNat = j := by
  have := e.toNat_lt
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]

/-- The end a slice builder records for the boundary `j`: `j` itself inside the block, the
    block end at or past it. -/
def sliceEnd (ep : Nat) (endPc : UInt32) (j : Nat) : UInt32 := if j < ep then j.toUInt32 else endPc

theorem sliceEnd_toNat_lt {endPc : UInt32} {j : Nat} (h : j < endPc.toNat) :
    (sliceEnd endPc.toNat endPc j).toNat = j := by
  simp only [sliceEnd, h, ↓reduceIte]
  exact toNat_toUInt32_of_lt h

theorem sliceEnd_ge {endPc : UInt32} {j : Nat} (h : endPc.toNat ≤ j) :
    sliceEnd endPc.toNat endPc j = endPc := by
  have h' : ¬ j < endPc.toNat := by omega
  simp only [sliceEnd, h', ↓reduceIte]

theorem buildPlainSliceLoop_spec (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    ∀ (fuel jCur : Nat) (slCu : UInt32), ∃ j n,
      buildPlainSliceLoop ir ep endPc fuel jCur slCu =
        ((sliceEnd ep endPc j).toUInt64 <<< 32) ||| (slCu + n.toUInt32).toUInt64 ∧
      CuRun ir ep jCur j n
  | 0, jCur, slCu => ⟨jCur, 0, by rw [u32_add_zero]; rfl, .refl _⟩
  | fuel + 1, jCur, slCu => by
    unfold buildPlainSliceLoop
    split
    · rename_i hj
      dsimp only
      split
      · refine ⟨jCur, 0, ?_, .refl _⟩
        simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]
      · obtain ⟨j, n, heq, hrun⟩ := buildPlainSliceLoop_spec ir ep endPc fuel
          (jCur + rawStrideOf (rawLoAt ir jCur)) (slCu + (rawMaxCuOf (rawLoAt ir jCur)).toUInt32)
        refine ⟨j, (ir.getSlot jCur).maxCu + n, ?_, .step hj ?_⟩
        · rw [heq, toUInt32_add, ← u32_add_assoc, rawMaxCuOf_eq]
        · rw [← rawStrideOf_eq]; exact hrun
    · rename_i hj
      refine ⟨jCur, 0, ?_, .refl _⟩
      simp only [u32_add_zero, sliceEnd, hj, ↓reduceIte]

/-- `out` is `sls` and one more slice from `slStartPc`, covering whole operations from `jCur`
    on and adding their costs to `slCu`. -/
def GuardedOut (ir : PackedIrProg) (ep : Nat) (endPc slStartPc slCuBefore : UInt32)
    (sls : Array MachSlice) (jCur : Nat) (slCu : UInt32) (out : Array MachSlice) : Prop :=
  ∃ j n kind, out = sls.push ⟨slStartPc, sliceEnd ep endPc j, slCuBefore, slCu + n.toUInt32, kind⟩ ∧
    CuRun ir ep jCur j n

theorem guardedOut_finish (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (jCur : Nat) (slStartPc slCuBefore slCu myDeopt : UInt32) (sls : Array MachSlice)
    (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32)
    (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
    (clob0 clob1 : Bool) :
    GuardedOut ir ep endPc slStartPc slCuBefore sls jCur slCu
      (finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
        g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1) :=
  ⟨jCur, 0, _, by rw [u32_add_zero]; rfl, .refl _⟩

theorem guardedOut_step {ir : PackedIrProg} {ep : Nat} {endPc slStartPc slCuBefore : UInt32}
    {sls : Array MachSlice} {jCur : Nat} {slCu : UInt32} {out : Array MachSlice} (hj : jCur < ep)
    (h : GuardedOut ir ep endPc slStartPc slCuBefore sls (jCur + rawStrideOf (rawLoAt ir jCur))
      (slCu + (rawMaxCuOf (rawLoAt ir jCur)).toUInt32) out) :
    GuardedOut ir ep endPc slStartPc slCuBefore sls jCur slCu out := by
  obtain ⟨j, n, kind, heq, hrun⟩ := h
  refine ⟨j, (ir.getSlot jCur).maxCu + n, kind, ?_, .step hj ?_⟩
  · rw [heq, toUInt32_add, ← u32_add_assoc, rawMaxCuOf_eq]
  · rw [← rawStrideOf_eq]; exact hrun

theorem buildGuardedSliceLoop_spec (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (slStartPc slCuBefore myDeopt : UInt32) (sls : Array MachSlice) :
    ∀ (innerFuel jCur : Nat)
      (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32) (g0Explicit : Bool)
      (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32) (g1Explicit : Bool)
      (writtenMask : UInt16) (clob0 clob1 : Bool) (slCu : UInt32),
      GuardedOut ir ep endPc slStartPc slCuBefore sls jCur slCu
        (buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
          innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
          hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    guardedOut_finish ..
  | innerFuel + 1, jCur, g0Ws, g0Wr, g0Base, g0Min, g0Span, g0Explicit,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, g1Explicit, writtenMask, clob0, clob1, slCu => by
    unfold buildGuardedSliceLoop
    dsimp +zetaHave
    split
    · rename_i hj
      split
      · exact guardedOut_finish ..
      · split
        · split
          · exact guardedOut_step hj (buildGuardedSliceLoop_spec ..)
          · exact guardedOut_finish ..
        · split
          · exact guardedOut_finish ..
          · apply fastWinInfoRawCPS_prop
              (fun arr : Array MachSlice => GuardedOut ir ep endPc slStartPc slCuBefore sls jCur slCu arr)
            · intro a b c d e
              repeat (first
                | exact guardedOut_finish ..
                | exact guardedOut_step hj (guardedOut_finish ..)
                | exact guardedOut_step hj (buildGuardedSliceLoop_spec ..)
                | split)
            · split
              · exact guardedOut_finish ..
              · exact guardedOut_step hj (buildGuardedSliceLoop_spec ..)
    · exact guardedOut_finish ..

/-! ## 4. The slices of one block -/

theorem fastWinInfoRawCPS_cases {α : Type} (P : α → Prop) (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (onHit : UInt8 → Bool → Reg → Int32 → UInt32 → α) (onMiss : Unit → α)
    (hHit : 24 ≤ IrOpView.byte0 lo → ∀ a b c d e, P (onHit a b c d e)) (hMiss : P (onMiss ())) :
    P (fastWinInfoRawCPS ir pc lo onHit onMiss) := by
  rcases tag_cases (IrOpView.byte0 lo) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    have h24 : 24 ≤ IrOpView.byte0 lo :=
      UInt8.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt8.le_iff_toNat_le.mp h))
    exact fastWinInfoRawCPS_prop P ir pc lo onHit onMiss (hHit h24) hMiss
  all_goals first
    | exact fastWinInfoRawCPS_prop P ir pc lo onHit onMiss (hHit (by rw [h]; decide)) hMiss
    | (unfold fastWinInfoRawCPS
       simp only [h]
       exact hMiss)

theorem pubkeySliceRaw_some {ir : PackedIrProg} {pc : Nat} {id : UInt32} {lo : UInt64}
    {kind : SliceKind} (h : pubkeySliceRaw? ir pc id lo = some kind) : 24 ≤ IrOpView.byte0 lo := by
  unfold pubkeySliceRaw? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact UInt8.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt8.le_iff_toNat_le.mp hc.1))
  · cases h

/-- `sls` partitions the operations from slot `cur` on. Each slice starts where the previous one
    ended, covers whole operations that start below `ep`, ends at an operation boundary below
    `ep` or else at `endPc`, records the compute units charged before it (`cu`) and inside it,
    and is plain unless its first slot holds a window operation or a macro (tag 24 and up). -/
inductive SliceChain (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    Nat → UInt32 → List MachSlice → Prop
  | nil (cur : Nat) (cu : UInt32) : SliceChain ir ep endPc cur cu []
  | cons {cur j n : Nat} {cu : UInt32} {sl : MachSlice} {rest : List MachSlice} :
      cur < ep → cur < j → CuRun ir ep cur j n →
      sl.startPc = cur.toUInt32 → sl.endPc = sliceEnd ep endPc j →
      sl.cuConsumedBefore = cu → sl.sliceCu = n.toUInt32 →
      (sl.kind ≠ .plain → 24 ≤ machSlotTag ir cur) →
      SliceChain ir ep endPc sl.endPc.toNat (cu + sl.sliceCu) rest →
      SliceChain ir ep endPc cur cu (sl :: rest)

theorem SliceChain.nil_of_ge {ir : PackedIrProg} {ep : Nat} {endPc : UInt32} {cur : Nat}
    {cu : UInt32} {l : List MachSlice} (h : SliceChain ir ep endPc cur cu l) (hge : ep ≤ cur) :
    l = [] := by
  cases h with
  | nil => rfl
  | cons hlt => omega

/-- What the slice partitioner returns from `(rem, cur, cu, sls)`: `sls` followed by a chain
    from `cur`, non-empty while slots remain, and ending at `endPc` when the fuel suffices. -/
def OuterSpec (ir : PackedIrProg) (endPc : UInt32) (rem cur : Nat) (cu : UInt32)
    (sls out : Array MachSlice) : Prop :=
  ∃ new : List MachSlice, out = sls ++ new.toArray ∧
    SliceChain ir endPc.toNat endPc cur cu new ∧
    (cur < endPc.toNat → 0 < rem → new ≠ []) ∧
    (endPc.toNat - cur ≤ rem → ∀ sl, new.getLast? = some sl → sl.endPc = endPc)

theorem outerSpec_cons {ir : PackedIrProg} {endPc : UInt32} {rem cur : Nat} {cu : UInt32}
    {sls out : Array MachSlice} {sl : MachSlice} {j n next : Nat}
    (hcur : cur < endPc.toNat) (hj : cur < j) (hrun : CuRun ir endPc.toNat cur j n)
    (hs : sl.startPc = cur.toUInt32) (he : sl.endPc = sliceEnd endPc.toNat endPc j)
    (hc : sl.cuConsumedBefore = cu) (hn : sl.sliceCu = n.toUInt32)
    (hk : sl.kind ≠ .plain → 24 ≤ machSlotTag ir cur)
    (hnext : next = sl.endPc.toNat ∨ next = j)
    (ih : OuterSpec ir endPc rem next (cu + sl.sliceCu) (sls.push sl) out) :
    OuterSpec ir endPc (rem + 1) cur cu sls out := by
  obtain ⟨rest, hout, hchain, hne, hlast⟩ := ih
  have hnj : (j < endPc.toNat → next = j ∧ sl.endPc.toNat = j) ∧
      (endPc.toNat ≤ j → endPc.toNat ≤ next ∧ sl.endPc = endPc) := by
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have : sl.endPc.toNat = j := by rw [he]; exact sliceEnd_toNat_lt hlt
      rcases hnext with h | h <;> omega
    · have : sl.endPc = endPc := by rw [he]; exact sliceEnd_ge hge
      rcases hnext with h | h
      · exact ⟨by rw [h, this]; exact Nat.le_refl _, this⟩
      · rw [h]; exact ⟨hge, this⟩
  refine ⟨sl :: rest, ?_, ?_, fun _ _ => List.cons_ne_nil _ _, ?_⟩
  · rw [hout]
    apply Array.ext'
    simp
  · refine .cons hcur hj hrun hs he hc hn hk ?_
    by_cases hlt : j < endPc.toNat
    · rw [(hnj.1 hlt).2, ← (hnj.1 hlt).1]; exact hchain
    · rw [hchain.nil_of_ge (hnj.2 (by omega)).1]; exact .nil _ _
  · intro hfuel sl' hsl'
    cases rest with
    | nil =>
      have : sl' = sl := by simpa using hsl'.symm
      rw [this]
      by_cases hlt : j < endPc.toNat
      · have h1 := (hnj.1 hlt).1
        by_cases hrem : 0 < rem
        · exact absurd rfl (hne (by omega) hrem)
        · omega
      · exact (hnj.2 (by omega)).2
    | cons r rest =>
      refine hlast ?_ sl' (by simpa using hsl')
      by_cases hlt : j < endPc.toNat
      · have h1 := (hnj.1 hlt).1
        omega
      · have h1 := (hnj.2 (by omega)).1
        omega

theorem push_last {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[(a.push x).size - 1]! = x := by
  simp

theorem stride_lt (ir : PackedIrProg) (cur : Nat) : cur < cur + rawStrideOf (rawLoAt ir cur) := by
  rw [rawStrideOf_eq]
  have := (ir.getSlot cur).slotStride_pos
  omega

theorem outerSpec_guarded {ir : PackedIrProg} {endPc : UInt32} {rem cur : Nat} {cu : UInt32}
    {sls : Array MachSlice} (d' : UInt32) {X : Array MachSlice} (hcur : cur < endPc.toNat)
    (hk : 24 ≤ IrOpView.byte0 (rawLoAt ir cur))
    (hX : GuardedOut ir endPc.toNat endPc cur.toUInt32 cu sls (cur + rawStrideOf (rawLoAt ir cur))
      (rawMaxCuOf (rawLoAt ir cur)).toUInt32 X)
    (ih : ∀ (cur' : Nat) (cu' : UInt32) (sls' : Array MachSlice),
      OuterSpec ir endPc rem cur' cu' sls'
        (buildSlicesOuterLoop ir endPc.toNat endPc rem cur' cu' sls' d').1) :
    OuterSpec ir endPc (rem + 1) cur cu sls
      (buildSlicesOuterLoop ir endPc.toNat endPc rem (X[X.size - 1]!).endPc.toNat
        (cu + (X[X.size - 1]!).sliceCu) X d').1 := by
  obtain ⟨j, n, kind, rfl, hrun⟩ := hX
  rw [push_last]
  refine outerSpec_cons (j := j) (n := (ir.getSlot cur).maxCu + n) hcur ?_ ?_ rfl rfl rfl ?_
    (fun _ => by rw [machSlotTag_eq_raw]; exact hk) (.inl rfl) (ih _ _ _)
  · have h1 := stride_lt ir cur
    have h2 := hrun.le
    omega
  · refine .step hcur ?_
    rw [← rawStrideOf_eq]; exact hrun
  · show (rawMaxCuOf (rawLoAt ir cur)).toUInt32 + n.toUInt32 = _
    rw [toUInt32_add, rawMaxCuOf_eq]

/-- **The slice partitioner builds a chain.** -/
theorem buildSlicesOuterLoop_spec (ir : PackedIrProg) (endPc : UInt32) :
    ∀ (rem cur : Nat) (cu : UInt32) (sls : Array MachSlice) (d : UInt32),
      OuterSpec ir endPc rem cur cu sls (buildSlicesOuterLoop ir endPc.toNat endPc rem cur cu sls d).1
  | 0, cur, cu, sls, d =>
    ⟨[], by simp [buildSlicesOuterLoop], .nil _ _, fun _ h => absurd h (Nat.lt_irrefl 0),
      fun _ _ h => by cases h⟩
  | rem + 1, cur, cu, sls, d => by
    unfold buildSlicesOuterLoop
    split
    · rename_i hcur
      dsimp only
      split
      · rename_i kind hpk
        refine outerSpec_cons (j := cur + rawStrideOf (rawLoAt ir cur))
          (n := (ir.getSlot cur).maxCu + 0) hcur (stride_lt ir cur) ?_ rfl rfl rfl ?_
          (fun _ => by rw [machSlotTag_eq_raw]; exact pubkeySliceRaw_some hpk) (.inr rfl)
          (buildSlicesOuterLoop_spec ir endPc rem _ _ _ _)
        · refine .step hcur ?_
          rw [← rawStrideOf_eq]; exact .refl _
        · show (rawMaxCuOf (rawLoAt ir cur)).toUInt32 = _
          rw [rawMaxCuOf_eq, Nat.add_zero]
      · split
        · rename_i htag
          have hk : 24 ≤ IrOpView.byte0 (rawLoAt ir cur) := by
            rw [beq_iff_eq.mp htag]; decide
          refine outerSpec_guarded _ hcur hk ?_ (fun _ _ _ => buildSlicesOuterLoop_spec ir endPc rem _ _ _ _)
          split
          · exact guardedOut_finish ..
          · exact buildGuardedSliceLoop_spec ..
        · apply fastWinInfoRawCPS_cases
            (fun r : Array MachSlice × UInt32 => OuterSpec ir endPc (rem + 1) cur cu sls r.1)
          · intro hk a b c e f
            refine outerSpec_guarded _ hcur hk ?_ (fun _ _ _ => buildSlicesOuterLoop_spec ir endPc rem _ _ _ _)
            split
            · exact guardedOut_finish ..
            · exact buildGuardedSliceLoop_spec ..
          · obtain ⟨j, n, hpk, hrun⟩ := buildPlainSliceLoop_spec ir endPc.toNat endPc
              (endPc.toNat - (cur + rawStrideOf (rawLoAt ir cur))) (cur + rawStrideOf (rawLoAt ir cur))
              (rawMaxCuOf (rawLoAt ir cur)).toUInt32
            rw [hpk, unpack_hi, unpack_lo]
            refine outerSpec_cons (j := j) (n := (ir.getSlot cur).maxCu + n) hcur ?_ ?_ rfl rfl rfl ?_
              (fun h => absurd rfl h) (.inl rfl) (buildSlicesOuterLoop_spec ir endPc rem _ _ _ _)
            · have h1 := stride_lt ir cur
              have h2 := hrun.le
              omega
            · refine .step hcur ?_
              rw [← rawStrideOf_eq]; exact hrun
            · show (rawMaxCuOf (rawLoAt ir cur)).toUInt32 + n.toUInt32 = _
              rw [toUInt32_add, rawMaxCuOf_eq]
    · rename_i hcur
      exact ⟨[], by simp, .nil _ _, fun h => absurd h hcur, fun _ _ h => by cases h⟩

/-! ## 5. Per-slice facts of a chain -/

/-- What a chain over the block `[sp, endPc)` records of the slice `sl` followed by `next`:
    `N` compute units are charged by the whole operations from `sp` to the slice, `n` by the
    whole operations of the slice, which lead to the boundary `j`. -/
structure SliceFact (ir : PackedIrProg) (sp : Nat) (endPc : UInt32) (sl : MachSlice)
    (next : Option MachSlice) (j N n : Nat) : Prop where
  before : CuRun ir endPc.toNat sp sl.startPc.toNat N
  run : CuRun ir endPc.toNat sl.startPc.toNat j n
  start_lt : sl.startPc.toNat < endPc.toNat
  nonempty : sl.startPc.toNat < j
  endPc_eq : sl.endPc = sliceEnd endPc.toNat endPc j
  cuBefore : sl.cuConsumedBefore = N.toUInt32
  sliceCu : sl.sliceCu = n.toUInt32
  kind : sl.kind ≠ .plain → 24 ≤ machSlotTag ir sl.startPc.toNat
  next_start : ∀ nx, next = some nx → j < endPc.toNat ∧ nx.startPc = sl.endPc

theorem SliceChain.facts {ir : PackedIrProg} {endPc : UInt32} {sp cur : Nat} {cu : UInt32}
    {l : List MachSlice} (h : SliceChain ir endPc.toNat endPc cur cu l) :
    ∀ (N0 : Nat), CuRun ir endPc.toNat sp cur N0 → cu = N0.toUInt32 →
      ∀ (si : Nat) (sl : MachSlice), l[si]? = some sl →
        ∃ j N n, SliceFact ir sp endPc sl l[si + 1]? j N n := by
  induction h with
  | nil => intro N0 _ _ si sl hsl; simp at hsl
  | @cons cur j n cu sl0 rest hcur hj hrun hs he hc hn hk hrest ih =>
    intro N0 hN0 hcu si sl hsl
    have hstart : sl0.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    have hnext : ∀ nx, rest[0]? = some nx → j < endPc.toNat ∧ nx.startPc = sl0.endPc := by
      intro nx hnx
      cases hrest with
      | nil => simp at hnx
      | @cons _ j' n' _ sl1 rest1 hcur' hj' hrun' hs' =>
        have hnx' : sl1 = nx := by simpa using hnx
        subst hnx'
        refine ⟨?_, ?_⟩
        · apply Classical.byContradiction
          intro hge
          rw [he, sliceEnd_ge (by omega)] at hcur'
          exact Nat.lt_irrefl _ hcur'
        · rw [hs']
          exact UInt32.ofNat_toNat
    cases si with
    | zero =>
      have hsl' : sl0 = sl := by simpa using hsl
      subst hsl'
      exact ⟨j, N0, n, ⟨by rw [hstart]; exact hN0, by rw [hstart]; exact hrun,
        by rw [hstart]; exact hcur, by rw [hstart]; exact hj, he, by rw [hc, hcu], hn,
        by rw [hstart]; exact hk, fun nx h => hnext nx (by simpa using h)⟩⟩
    | succ k =>
      have hsl' : rest[k]? = some sl := by simpa using hsl
      have hlt : j < endPc.toNat := by
        cases hr : rest with
        | nil => rw [hr] at hsl'; simp at hsl'
        | cons r rs => exact (hnext r (by rw [hr]; rfl)).1
      have hend : sl0.endPc.toNat = j := by rw [he]; exact sliceEnd_toNat_lt hlt
      obtain ⟨j', N, n', hf⟩ := ih (N0 + n) (by rw [hend]; exact hN0.trans hrun)
        (by rw [hcu, hn, toUInt32_add]) k sl hsl'
      exact ⟨j', N, n', by rw [List.getElem?_cons_succ]; exact hf⟩

theorem isEmpty_false {α : Type} {a : Array α} (h : 0 < a.size) : a.isEmpty = false := by
  first
    | (show decide (a.size = 0) = false; exact decide_eq_false (by omega))
    | (simp [Array.isEmpty]; omega)

/-- The slices of `b` are a complete chain over `[b.startPc, b.endPc)`. -/
structure BlockSlices (ir : PackedIrProg) (b : MachBlock) : Prop where
  chain : SliceChain ir b.endPc.toNat b.endPc b.startPc.toNat 0 b.slices.toList
  nonempty : b.slices.toList ≠ []
  last : ∀ sl, b.slices.toList.getLast? = some sl → sl.endPc = b.endPc

theorem BlockSlices.size_pos {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) :
    0 < b.slices.size := by
  have := h.nonempty
  cases hs : b.slices.toList with
  | nil => exact absurd hs this
  | cons x xs =>
    have : b.slices.size = (x :: xs).length := by rw [← hs]; rfl
    rw [this]; exact Nat.succ_pos _

/-- **Every slice of a planned block.** Slice `si` starts on an operation boundary reached from
    the block start, covers whole operations up to a boundary `j`, ends at `j` when another
    slice follows (which starts there) and at the block end otherwise, and records the compute
    units charged before it and inside it. -/
theorem BlockSlices.slice {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) (si : Nat)
    (hsi : si < b.slices.size) :
    ∃ j N n, SliceFact ir b.startPc.toNat b.endPc b.slices[si]! b.slices[si + 1]? j N n := by
  have hget : b.slices.toList[si]? = some b.slices[si]! := by
    rw [getElem!_pos b.slices si hsi]
    simp [hsi]
  obtain ⟨j, N, n, hf⟩ := h.chain.facts (sp := b.startPc.toNat) 0 (.refl _) rfl si _ hget
  exact ⟨j, N, n, by simpa using hf⟩

theorem BlockSlices.first {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) :
    b.slices[0]!.startPc = b.startPc := by
  have hpos := h.size_pos
  have hc := h.chain
  have hget : b.slices.toList[0]? = some b.slices[0]! := by
    rw [getElem!_pos b.slices 0 hpos]
    simp [hpos]
  generalize b.slices.toList = l at hc hget
  cases hc with
  | nil => simp at hget
  | @cons _ _ _ _ sl rest _ _ _ hs =>
    have : sl = b.slices[0]! := by simpa using hget
    rw [← this, hs]
    exact UInt32.ofNat_toNat

theorem BlockSlices.last_end {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) :
    b.slices[b.slices.size - 1]!.endPc = b.endPc := by
  have hpos := h.size_pos
  refine h.last _ ?_
  rw [getElem!_pos b.slices (b.slices.size - 1) (by omega)]
  simp [List.getLast?_eq_getElem?]

theorem BlockSlices.chained {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) (si : Nat)
    (hsi : si + 1 < b.slices.size) : b.slices[si]!.endPc = b.slices[si + 1]!.startPc := by
  obtain ⟨j, N, n, hf⟩ := h.slice si (by omega)
  have hn : b.slices[si + 1]? = some b.slices[si + 1]! := by
    rw [getElem!_pos b.slices (si + 1) hsi]
    simp [hsi]
  exact (hf.next_start _ hn).2.symm

/-- A slice that is not the last one ends on an operation boundary. -/
theorem BlockSlices.aligned_inner {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b)
    (si : Nat) (hsi : si + 1 < b.slices.size) :
    Strides ir b.slices[si]!.startPc.toNat b.slices[si]!.endPc.toNat := by
  obtain ⟨j, N, n, hf⟩ := h.slice si (by omega)
  have hn : b.slices[si + 1]? = some b.slices[si + 1]! := by
    rw [getElem!_pos b.slices (si + 1) hsi]
    simp [hsi]
  rw [hf.endPc_eq, sliceEnd_toNat_lt (hf.next_start _ hn).1]
  exact hf.run.strides

/-- Every slice starts on an operation boundary reached from the block start. -/
theorem BlockSlices.start_strides {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b)
    (si : Nat) (hsi : si < b.slices.size) :
    Strides ir b.startPc.toNat b.slices[si]!.startPc.toNat := by
  obtain ⟨j, N, n, hf⟩ := h.slice si hsi
  exact hf.before.strides

/-- **The slices of a planned block are chained**, once the block itself ends on an operation
    boundary. -/
theorem BlockSlices.slicesChained {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b)
    (hal : Strides ir b.startPc.toNat b.endPc.toNat) : SlicesChained ir b := by
  have hpos := h.size_pos
  have hne : b.slices.isEmpty = false := isEmpty_false hpos
  refine ⟨fun si hsi => ?_, fun si hsi => ?_⟩
  · have hsi' : si < b.slices.size := by omega
    simp only [sliceOf, hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlast : si + 1 < b.slices.size
    · exact h.aligned_inner si hlast
    · have hsi1 : si = b.slices.size - 1 := by omega
      obtain ⟨j, N, n, hf⟩ := h.slice si hsi'
      have hend : b.slices[si]!.endPc = b.endPc := by rw [hsi1]; exact h.last_end
      rw [hend]
      exact hf.before.strides.tail hal (Nat.le_of_lt hf.start_lt)
  · simp only [sliceOf, hne, Bool.false_eq_true, ↓reduceIte]
    exact h.chained si hsi

/-- Bounds of every slice of a planned block, in the form the planners iterate them. -/
theorem BlockSlices.sliceOf_facts {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b) :
    (sliceOf b 0).startPc = b.startPc ∧
    (sliceOf b (max 1 b.slices.size - 1)).endPc = b.endPc ∧
    ∀ si, si < max 1 b.slices.size →
      (sliceOf b si).startPc.toNat < (sliceOf b si).endPc.toNat ∧
      (sliceOf b si).endPc.toNat ≤ b.endPc.toNat := by
  have hpos := h.size_pos
  have hso : ∀ si, sliceOf b si = b.slices[si]! := fun si => by
    simp only [sliceOf, isEmpty_false hpos, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [hso]; exact h.first, ?_, fun si hsi => ?_⟩
  · have e : max 1 b.slices.size - 1 = b.slices.size - 1 := by omega
    rw [hso, e]
    exact h.last_end
  · rw [hso]
    obtain ⟨j, N, n, hf⟩ := h.slice si (by omega)
    by_cases hj : j < b.endPc.toNat
    · rw [hf.endPc_eq, sliceEnd_toNat_lt hj]
      exact ⟨hf.nonempty, Nat.le_of_lt hj⟩
    · rw [hf.endPc_eq, sliceEnd_ge (by omega)]
      exact ⟨hf.start_lt, Nat.le_refl _⟩

/-! ## 6. The blocks of `buildMachPlan` -/

theorem buildMachBlocksLoop_forall (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet)
    (P : MachBlock → Prop)
    (hP : ∀ i bid s e oocs faults d, s.toNat < e.toNat →
      P (buildOneMachBlock ir cfg i bid s e oocs faults d).1) :
    ∀ rem i blks oocs faults d, (∀ b ∈ blks.toList, P b) →
      ∀ b ∈ (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1.toList, P b
  | 0, _, _, _, _, _, hblks => hblks
  | rem + 1, i, blks, oocs, faults, d, hblks => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · rename_i hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        apply buildMachBlocksLoop_forall ir cfg live P hP rem (i + 1)
        intro b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
        rcases hb with hmem | rfl
        · exact hblks b hmem
        · exact hP _ _ _ _ _ _ _ hcov.1.1.1
      · exact buildMachBlocksLoop_forall ir cfg live P hP rem (i + 1) blks oocs faults d hblks
    · exact hblks

theorem buildOneMachBlock_blockSlices (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat)
    (bid s e : UInt32) (oocs : Array ColdOocBlockDesc) (faults : Array FaultDesc) (d : UInt32)
    (hlt : s.toNat < e.toNat) :
    BlockSlices ir (buildOneMachBlock ir cfg i bid s e oocs faults d).1 := by
  obtain ⟨new, hout, hchain, hne, hlast⟩ :=
    buildSlicesOuterLoop_spec ir e (e.toNat - s.toNat) s.toNat 0 #[] d
  have hsl : (buildOneMachBlock ir cfg i bid s e oocs faults d).1.slices.toList = new := by
    show (buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat) s.toNat 0 #[] d).1.toList = new
    rw [hout]; simp
  exact ⟨by rw [hsl]; exact hchain, by rw [hsl]; exact hne hlt (by omega),
    by rw [hsl]; exact hlast (Nat.le_refl _)⟩

theorem buildMachPlan_blocks (ir : PackedIrProg) (cfg : CfgSummary) :
    (buildMachPlan ir cfg).blocks =
      (buildMachBlocksLoop (Reach.directView ir) (directBounds (Reach.directView ir) cfg)
        (Reach.mask ir cfg)
        (min (directBounds (Reach.directView ir) cfg).blockStart.size
          (directBounds (Reach.directView ir) cfg).blockEnd.size) 0 #[] #[] #[] 0).1 := rfl

theorem Strides.congr {ir ir' : PackedIrProg} (h : ∀ pc, ir'.getSlot pc = ir.getSlot pc) {a b : Nat}
    (hs : Strides ir' a b) : Strides ir a b := by
  induction hs with
  | refl => exact .refl _
  | step _ ih => exact .step (h _ ▸ ih)

theorem CuRun.congr {ir ir' : PackedIrProg} (h : ∀ pc, ir'.getSlot pc = ir.getSlot pc)
    {ep a b n : Nat} (hs : CuRun ir' ep a b n) : CuRun ir ep a b n := by
  induction hs with
  | refl => exact .refl _
  | step hlt _ ih => rw [h]; exact .step hlt (h _ ▸ ih)

theorem SliceChain.congr {ir ir' : PackedIrProg} (h : ∀ pc, ir'.getSlot pc = ir.getSlot pc)
    (ht : ∀ pc, machSlotTag ir' pc = machSlotTag ir pc) {ep : Nat} {endPc : UInt32} {cur : Nat}
    {cu : UInt32} {l : List MachSlice} (hs : SliceChain ir' ep endPc cur cu l) :
    SliceChain ir ep endPc cur cu l := by
  induction hs with
  | nil => exact .nil _ _
  | cons hcur hj hrun hs he hc hn hk _ ih =>
    exact .cons hcur hj (hrun.congr h) hs he hc hn (fun hne => ht _ ▸ hk hne) ih

/-- **Every block of `buildMachPlan` carries a complete chain of slices** over the slots of `ir`. -/
theorem buildMachPlan_blockSlices (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, BlockSlices ir b := by
  rw [buildMachPlan_blocks]
  refine buildMachBlocksLoop_forall _ _ _ (BlockSlices ir) ?_ _ _ _ _ _ _ (fun _ h => by cases h)
  intro i bid s e oocs faults d hlt
  have h := buildOneMachBlock_blockSlices (Reach.directView ir) (directBounds (Reach.directView ir) cfg)
    i bid s e oocs faults d hlt
  exact ⟨SliceChain.congr (ir := ir) (ir' := Reach.directView ir) (fun _ => rfl) (fun _ => rfl) h.chain,
    h.nonempty, h.last⟩

theorem buildMachPlan_block_lt (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, b.startPc.toNat < b.endPc.toNat := by
  rw [buildMachPlan_blocks]
  exact buildMachBlocksLoop_forall _ _ _ (fun b => b.startPc.toNat < b.endPc.toNat)
    (fun _ _ _ _ _ _ _ hlt => hlt) _ _ _ _ _ _ (fun _ h => by cases h)

/-- **`SlicesChained` for the production planner.** Each block of `buildMachPlan` that ends on
    an operation boundary has its slices chained from operation boundary to operation
    boundary. -/
theorem buildMachPlan_slicesChained (ir : PackedIrProg) (cfg : CfgSummary) (b : MachBlock)
    (hb : b ∈ (buildMachPlan ir cfg).blocks.toList)
    (hal : Strides ir b.startPc.toNat b.endPc.toNat) : SlicesChained ir b :=
  (buildMachPlan_blockSlices ir cfg b hb).slicesChained hal

/-- What holds of the bounds of any two candidate blocks, in this order, holds of the blocks. -/
theorem buildMachBlocksLoop_pairwise (R : UInt32 → UInt32 → UInt32 → UInt32 → Prop) (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet)
    (hord : ∀ i j, i < j → j < cfg.blockStart.size → R cfg.blockStart[i]! cfg.blockEnd[i]! cfg.blockStart[j]! cfg.blockEnd[j]!) :
    ∀ rem i blks oocs faults d,
      blks.toList.Pairwise (fun a b => R a.startPc a.endPc b.startPc b.endPc) →
      (∀ b ∈ blks.toList, ∀ k, i ≤ k → k < cfg.blockStart.size →
        R b.startPc b.endPc cfg.blockStart[k]! cfg.blockEnd[k]!) →
      (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1.toList.Pairwise
        (fun a b => R a.startPc a.endPc b.startPc b.endPc)
  | 0, _, _, _, _, _, hpw, _ => hpw
  | rem + 1, i, blks, oocs, faults, d, hpw, hinv => by
    unfold buildMachBlocksLoop
    split
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      dsimp only
      split
      · apply buildMachBlocksLoop_pairwise R ir cfg live hord rem (i + 1)
        · rw [Array.toList_push, List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact hinv a ha i (Nat.le_refl _) hin.1
        · intro b hb k hk hks
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
          rcases hb with hmem | rfl
          · exact hinv b hmem k (by omega) hks
          · exact hord i k (by omega) hks
      · exact buildMachBlocksLoop_pairwise R ir cfg live hord rem (i + 1) blks oocs faults d hpw
          (fun b hb k hk hks => hinv b hb k (by omega) hks)
    · exact hpw

theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by rw [Array.size_push]; omega), getElem!_pos a k h,
    Array.getElem_push_lt h]

theorem push_getElem!_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

/-- The bounds scanner keeps the starts ascending below the scan position, and closes every
    block but the last at the next start. -/
theorem directBoundsLoop_adjacent (hot : PackedIrProg) (hsize : hot.numSlots < 2 ^ 32) :
    ∀ (n pc : Nat) (starts ends : Array UInt32), pc + n ≤ hot.numSlots →
      starts.size = ends.size →
      (∀ k, k < starts.size → starts[k]!.toNat < pc) →
      (∀ k, k + 1 < starts.size → ends[k]! = starts[k + 1]!) →
      (∀ k, k + 1 < starts.size → starts[k]!.toNat < starts[k + 1]!.toNat) →
      (directBoundsLoop hot n pc starts ends).1.size = (directBoundsLoop hot n pc starts ends).2.size ∧
      (∀ k, k + 1 < (directBoundsLoop hot n pc starts ends).1.size →
        (directBoundsLoop hot n pc starts ends).2[k]! = (directBoundsLoop hot n pc starts ends).1[k + 1]!) ∧
      (∀ k, k + 1 < (directBoundsLoop hot n pc starts ends).1.size →
        (directBoundsLoop hot n pc starts ends).1[k]!.toNat <
          (directBoundsLoop hot n pc starts ends).1[k + 1]!.toNat)
  | 0, _, _, _, _, hsz, _, hadj, hinc => ⟨hsz, hadj, hinc⟩
  | n + 1, pc, starts, ends, hpc, hsz, hlt, hadj, hinc => by
    unfold directBoundsLoop
    split
    · have hpc32 : pc.toUInt32.toNat = pc := by
        simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show pc < 2 ^ 32 by omega)]
      have hsz' : (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).size =
          ends.size := by
        split
        · exact array_set_bang_size _ _ _
        · rfl
      refine directBoundsLoop_adjacent hot hsize n (pc + 1) _ _ (by omega) ?_ ?_ ?_ ?_
      · rw [Array.size_push, Array.size_push, hsz', hsz]
      · intro k hk
        rw [Array.size_push] at hk
        by_cases hks : k < starts.size
        · rw [push_getElem!_lt _ _ hks]
          have := hlt k hks
          omega
        · have : k = starts.size := by omega
          rw [this, push_getElem!_eq, hpc32]
          omega
      · intro k hk
        rw [Array.size_push] at hk
        have hpos : starts.size > 0 := by omega
        simp only [hpos, ↓reduceIte]
        rw [push_getElem!_lt _ _ (by rw [array_set_bang_size]; omega)]
        by_cases hks : k + 1 < starts.size
        · rw [getElem_bang_set_bang_ne _ _ _ _ (by omega), push_getElem!_lt _ _ hks]
          exact hadj k hks
        · have hk1 : k + 1 = starts.size := by omega
          have hk2 : starts.size - 1 = k := by omega
          rw [hk2, getElem_bang_set_bang_self _ _ _ (by omega), hk1, push_getElem!_eq]
      · intro k hk
        rw [Array.size_push] at hk
        rw [push_getElem!_lt _ _ (show k < starts.size by omega)]
        by_cases hks : k + 1 < starts.size
        · rw [push_getElem!_lt _ _ hks]
          exact hinc k hks
        · have hk1 : k + 1 = starts.size := by omega
          rw [hk1, push_getElem!_eq, hpc32]
          exact hlt k (by omega)
    · exact directBoundsLoop_adjacent hot hsize n (pc + 1) starts ends (by omega) hsz
        (fun k hk => Nat.lt_succ_of_lt (hlt k hk)) hadj hinc

/-- The scan's bounds: every block ends at or before every later start. -/
theorem scan_ordered (ir : PackedIrProg) (hsize : ir.numSlots < 2 ^ 32) :
    (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1.size = (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2.size ∧
    ∀ i j, i < j → j < (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1.size →
      (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2[i]!.toNat ≤ (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1[j]!.toNat := by
  obtain ⟨hs, hadj, hinc⟩ := directBoundsLoop_adjacent (Reach.directView ir) hsize
    ir.numSlots 0 #[] #[] (by show 0 + ir.numSlots ≤ ir.numSlots; omega) rfl (fun k hk => by cases hk)
    (fun k hk => by cases hk) (fun k hk => by cases hk)
  refine ⟨hs, ?_⟩
  generalize (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1 = starts at hadj hinc
  generalize (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2 = ends at hadj
  have mono : ∀ d i, i + d < starts.size → starts[i]!.toNat ≤ starts[i + d]!.toNat := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hinc (i + d) (by omega)
      rw [show i + (d + 1) = i + d + 1 by omega]
      omega
  intro i j hij hj
  rw [hadj i (by omega)]
  have := mono (j - (i + 1)) (i + 1) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at this
  exact this

theorem directBounds_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    (directBounds (Reach.directView ir) cfg).blockStart =
      (BlockOrder.arrange cfg.rpoOrder (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1 (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2).1 ∧
    (directBounds (Reach.directView ir) cfg).blockEnd =
      (BlockOrder.arrange cfg.rpoOrder (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1 (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2).2 := ⟨rfl, rfl⟩

/-- **In program order every block ends at or before the start of every later block.** -/
theorem buildMachPlan_blocks_ordered (ir : PackedIrProg) (cfg : CfgSummary) (hnat : cfg.rpoOrder = #[])
    (hsize : ir.numSlots < 2 ^ 32) {i j : Nat} (hij : i < j)
    (hj : j < (buildMachPlan ir cfg).blocks.size) :
    (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[j]!.startPc.toNat := by
  have H : (buildMachPlan ir cfg).blocks.toList.Pairwise (fun a b => a.endPc.toNat ≤ b.startPc.toNat) := by
    rw [buildMachPlan_blocks]
    refine buildMachBlocksLoop_pairwise (fun _ e s _ => e.toNat ≤ s.toNat) _ _ _ ?_ _ _ _ _ _ _ List.Pairwise.nil (fun _ h => by cases h)
    rw [(directBounds_eq ir cfg).1, (directBounds_eq ir cfg).2, hnat, BlockOrder.arrange_empty]
    exact (scan_ordered ir hsize).2
  have h := List.pairwise_iff_getElem.mp H i j
    (by simpa using (show i < (buildMachPlan ir cfg).blocks.size by omega)) (by simpa using hj) hij
  rw [getElem!_pos _ i (by omega), getElem!_pos _ j hj]
  simpa using h

/-- **Blocks do not overlap**, in whatever order they are laid out. -/
theorem buildMachPlan_blocks_disjoint (ir : PackedIrProg) (cfg : CfgSummary)
    (hsize : ir.numSlots < 2 ^ 32) {i j : Nat} (hij : i ≠ j)
    (hi : i < (buildMachPlan ir cfg).blocks.size) (hj : j < (buildMachPlan ir cfg).blocks.size) :
    (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[j]!.startPc.toNat ∨
    (buildMachPlan ir cfg).blocks[j]!.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[i]!.startPc.toNat := by
  have H : (buildMachPlan ir cfg).blocks.toList.Pairwise
      (fun a b => a.endPc.toNat ≤ b.startPc.toNat ∨ b.endPc.toNat ≤ a.startPc.toNat) := by
    rw [buildMachPlan_blocks]
    refine buildMachBlocksLoop_pairwise (fun s e s' e' => e.toNat ≤ s'.toNat ∨ e'.toNat ≤ s.toNat) _ _ _ ?_ _ _ _ _ _ _ List.Pairwise.nil
      (fun _ h => by cases h)
    obtain ⟨hs, ho⟩ := scan_ordered ir hsize
    rw [(directBounds_eq ir cfg).1, (directBounds_eq ir cfg).2]
    obtain ⟨n1, n2, at_, get, inj, _⟩ := BlockOrder.arrange_spec cfg.rpoOrder _ _ hs
    intro i j hij hj
    rw [n1] at hj
    obtain ⟨bi, si, ei⟩ := get i (by omega)
    obtain ⟨bj, sj, ej⟩ := get j hj
    rw [si, ei, sj, ej]
    rcases Nat.lt_trichotomy (at_ i) (at_ j) with h | h | h
    · exact .inl (ho _ _ h bj)
    · exact absurd (inj i j (by omega) hj h) (by omega)
    · exact .inr (ho _ _ h bi)
  have key : ∀ {i j : Nat}, i < j → j < (buildMachPlan ir cfg).blocks.size →
      (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[j]!.startPc.toNat ∨
      (buildMachPlan ir cfg).blocks[j]!.endPc.toNat ≤ (buildMachPlan ir cfg).blocks[i]!.startPc.toNat := fun {i j} hij hj => by
    have h := List.pairwise_iff_getElem.mp H i j
      (by simpa using (show i < (buildMachPlan ir cfg).blocks.size by omega)) (by simpa using hj) hij
    rw [getElem!_pos _ i (by omega), getElem!_pos _ j hj]
    simpa using h
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key h hj
  · exact (key h hi).symm

/-- **Block starts are pairwise distinct**: a pc label is the start of at most one block. -/
theorem buildMachPlan_startPc_inj (ir : PackedIrProg) (cfg : CfgSummary)
    (hsize : ir.numSlots < 2 ^ 32) {i j : Nat}
    (hi : i < (buildMachPlan ir cfg).blocks.size) (hj : j < (buildMachPlan ir cfg).blocks.size)
    (heq : (buildMachPlan ir cfg).blocks[i]!.startPc = (buildMachPlan ir cfg).blocks[j]!.startPc) :
    i = j := by
  have hlt : ∀ k, k < (buildMachPlan ir cfg).blocks.size →
      (buildMachPlan ir cfg).blocks[k]!.startPc.toNat < (buildMachPlan ir cfg).blocks[k]!.endPc.toNat := by
    intro k hk
    rw [getElem!_pos _ k hk]
    exact buildMachPlan_block_lt ir cfg _ (Array.getElem_mem_toList hk)
  apply Classical.byContradiction
  intro hne
  have h1 := hlt i hi
  have h2 := hlt j hj
  rcases buildMachPlan_blocks_disjoint ir cfg hsize hne hi hj with h | h
  · rw [heq] at h1; omega
  · rw [← heq] at h2; omega

/-- There are no more blocks than slots. -/
theorem buildMachPlan_blocks_le (ir : PackedIrProg) (cfg : CfgSummary) (hsize : ir.numSlots < 2 ^ 32)
    (hlt : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, b.startPc.toNat < ir.numSlots) :
    (buildMachPlan ir cfg).blocks.size ≤ ir.numSlots := by
  have h := BlockOrder.length_le_of_lt ir.numSlots ((buildMachPlan ir cfg).blocks.toList.map fun b => b.startPc.toNat) ?_ fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact hlt b hb
  · simpa using h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList] at he
  refine absurd (buildMachPlan_startPc_inj ir cfg hsize hi hj ?_) (by omega)
  rw [getElem!_pos _ i hi, getElem!_pos _ j hj]
  exact UInt32.toNat_inj.mp he

/-! ## 7. The blocks the x86-64 layout iterates -/

theorem ofPlan_headers_size (p : MachPlan) : (X64Stream.ofPlan p).headers.size = p.blocks.size := by
  simp [X64Stream.ofPlan]

theorem ofPlan_header (p : MachPlan) (i : Nat) (hi : i < p.blocks.size) :
    (X64Stream.ofPlan p).headers[i]! = X64Stream.header p.blocks[i]! := by
  have hi' : i < (X64Stream.ofPlan p).headers.size := by rw [ofPlan_headers_size]; exact hi
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi]
  simp [X64Stream.ofPlan]

/-- The layout's block `i` is the planned block `i` after `X64Stream.localBlock`. -/
theorem ofPlan_block (p : MachPlan) (i : Nat) (hi : i < p.blocks.size) :
    (X64Stream.ofPlan p).block i = X64Stream.localBlock p.blocks[i]! := by
  rw [getElem!_pos _ i hi]
  simp [X64Stream.ofPlan, hi]

theorem localSlice_kind_plain (s : MachSlice) :
    (X64Stream.localSlice s).kind = .plain ↔ s.kind = .plain := by
  obtain ⟨_, _, _, _, k⟩ := s
  cases k <;> simp [X64Stream.localSlice]

theorem kind_beq_plain {k : SliceKind} (h : (k == SliceKind.plain) = true) : k = .plain := by
  cases k <;> first | rfl | cases h | exact absurd h (by decide)

theorem localBlock_startPc (b : MachBlock) : (X64Stream.localBlock b).startPc = b.startPc := rfl

theorem localBlock_endPc (b : MachBlock) : (X64Stream.localBlock b).endPc = b.endPc := rfl

theorem localBlock_blockMaxCu (b : MachBlock) :
    (X64Stream.localBlock b).blockMaxCu = b.blockMaxCu := rfl

theorem localBlock_blockId (b : MachBlock) : (X64Stream.localBlock b).blockId = b.blockId := rfl

theorem compactSlices_cases (s e : UInt32) (xs : Array MachSlice) :
    X64Stream.compactSlices s e xs = xs ∨
    (X64Stream.compactSlices s e xs = #[] ∧ xs.size = 1 ∧ xs[0]!.kind = .plain ∧
      xs[0]!.startPc = s ∧ xs[0]!.endPc = e ∧ xs[0]!.cuConsumedBefore = 0) := by
  unfold X64Stream.compactSlices
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr ⟨rfl, h.1.1.1.1, kind_beq_plain h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · exact .inl rfl

/-- **Slices of the layout's copy of a block.** `localBlock` keeps the bounds and, slice by
    slice, the start, the end, the compute units charged before, and the kind up to the erased
    deopt id. A block made of one plain slice is handed on with no slice array. -/
theorem sliceOf_localBlock (b : MachBlock) (si : Nat) (hsi : si < b.slices.size) :
    max 1 (X64Stream.localBlock b).slices.size = b.slices.size ∧
    (X64Stream.localBlock b).slices.size ≤ b.slices.size ∧
    (sliceOf (X64Stream.localBlock b) si).startPc = (sliceOf b si).startPc ∧
    (sliceOf (X64Stream.localBlock b) si).endPc = (sliceOf b si).endPc ∧
    (sliceOf (X64Stream.localBlock b) si).cuConsumedBefore = (sliceOf b si).cuConsumedBefore ∧
    (sliceOf (X64Stream.localBlock b) si).kind = (X64Stream.localSlice (sliceOf b si)).kind := by
  have hne : b.slices.isEmpty = false := isEmpty_false (by omega)
  have hmap : (b.slices.map X64Stream.localSlice)[si]! = X64Stream.localSlice b.slices[si]! := by
    rw [getElem!_pos _ si (by rw [Array.size_map]; exact hsi), getElem!_pos _ si hsi, Array.getElem_map]
  rcases compactSlices_cases b.startPc b.endPc (b.slices.map X64Stream.localSlice) with h | h
  · have hsl : (X64Stream.localBlock b).slices = b.slices.map X64Stream.localSlice := h
    have hne' : (X64Stream.localBlock b).slices.isEmpty = false := by
      rw [hsl]; exact isEmpty_false (by rw [Array.size_map]; omega)
    simp only [sliceOf, hne, hne', Bool.false_eq_true, ↓reduceIte]
    rw [hsl, hmap, Array.size_map]
    exact ⟨by omega, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hc, hsz, hk, hs, he, hcu⟩ := h
    have hsl : (X64Stream.localBlock b).slices = #[] := hc
    rw [Array.size_map] at hsz
    have h0 : si = 0 := by omega
    subst h0
    rw [hmap] at hk hs he hcu
    have hemp : (X64Stream.localBlock b).slices.isEmpty = true := by rw [hsl]; rfl
    simp only [sliceOf, hne, hemp, Bool.false_eq_true, ↓reduceIte]
    rw [hsl]
    refine ⟨by rw [hsz]; rfl, by rw [hsz]; exact Nat.zero_le _, hs.symm, he.symm, hcu.symm, hk.symm⟩

theorem slicesChained_localBlock {ir : PackedIrProg} {b : MachBlock} (hpos : 0 < b.slices.size)
    (h : SlicesChained ir b) : SlicesChained ir (X64Stream.localBlock b) := by
  refine ⟨fun si hsi => ?_, fun si hsi => ?_⟩
  · have hsz := (sliceOf_localBlock b 0 hpos).1
    have hsi' : si < b.slices.size := by omega
    obtain ⟨_, _, hs, he, _, _⟩ := sliceOf_localBlock b si hsi'
    rw [hs, he]
    exact h.aligned si (by omega)
  · have hle := (sliceOf_localBlock b 0 hpos).2.1
    obtain ⟨_, _, _, he, _, _⟩ := sliceOf_localBlock b si (by omega)
    obtain ⟨_, _, hs, _, _, _⟩ := sliceOf_localBlock b (si + 1) (by omega)
    rw [he, hs]
    exact h.chained si (by omega)

theorem localSlice_g2 {s : MachSlice} {x y : WindowGuardPlan}
    (h : (X64Stream.localSlice s).kind = .guarded2 x y) :
    ∃ x' y', s.kind = .guarded2 x' y' ∧ x.winSlot = x'.winSlot ∧ y.winSlot = y'.winSlot := by
  obtain ⟨_, _, _, _, k⟩ := s
  cases k with
  | plain => simp [X64Stream.localSlice] at h
  | guarded1 g => simp [X64Stream.localSlice] at h
  | guarded2 a b =>
    simp only [X64Stream.localSlice, SliceKind.guarded2.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, b, rfl, rfl, rfl⟩

/-- **The layout's copy of a planned block has the same slice structure**: chained slices from
    the block start to the block end, each non-empty and inside the block, and the guards of a
    two-guard slice keep their window registers. -/
theorem localBlock_slices {ir : PackedIrProg} {b : MachBlock} (h : BlockSlices ir b)
    (hal : Strides ir b.startPc.toNat b.endPc.toNat) :
    SlicesChained ir (X64Stream.localBlock b) ∧
    (sliceOf (X64Stream.localBlock b) 0).startPc = (X64Stream.localBlock b).startPc ∧
    (sliceOf (X64Stream.localBlock b) (max 1 (X64Stream.localBlock b).slices.size - 1)).endPc =
      (X64Stream.localBlock b).endPc ∧
    (∀ si, si < max 1 (X64Stream.localBlock b).slices.size →
      (sliceOf (X64Stream.localBlock b) si).startPc.toNat <
        (sliceOf (X64Stream.localBlock b) si).endPc.toNat ∧
      (sliceOf (X64Stream.localBlock b) si).endPc.toNat ≤ (X64Stream.localBlock b).endPc.toNat) ∧
    (∀ si x y, si < max 1 (X64Stream.localBlock b).slices.size →
      (sliceOf (X64Stream.localBlock b) si).kind = .guarded2 x y →
      ∃ x' y', si < b.slices.size ∧ b.slices[si]!.kind = .guarded2 x' y' ∧
        x.winSlot = x'.winSlot ∧ y.winSlot = y'.winSlot) := by
  have hpos := h.size_pos
  have hsz := (sliceOf_localBlock b 0 hpos).1
  obtain ⟨hf, hl, hs⟩ := h.sliceOf_facts
  refine ⟨slicesChained_localBlock hpos (h.slicesChained hal), ?_, ?_, ?_, ?_⟩
  · rw [(sliceOf_localBlock b 0 hpos).2.2.1]
    exact hf
  · have hlt : max 1 (X64Stream.localBlock b).slices.size - 1 < b.slices.size := by omega
    have e : max 1 (X64Stream.localBlock b).slices.size - 1 = max 1 b.slices.size - 1 := by omega
    rw [(sliceOf_localBlock b _ hlt).2.2.2.1, e]
    exact hl
  · intro si hsi
    have hsi' : si < b.slices.size := by omega
    obtain ⟨_, _, e1, e2, _, _⟩ := sliceOf_localBlock b si hsi'
    rw [e1, e2]
    exact hs si (by omega)
  · intro si x y hsi hk
    have hsi' : si < b.slices.size := by omega
    rw [(sliceOf_localBlock b si hsi').2.2.2.2.2] at hk
    have hso : sliceOf b si = b.slices[si]! := by
      simp only [sliceOf, isEmpty_false hpos, Bool.false_eq_true, ↓reduceIte]
    rw [hso] at hk
    obtain ⟨x', y', h1, h2, h3⟩ := localSlice_g2 hk
    exact ⟨x', y', hsi', h1, h2, h3⟩

/-- **The slices the XMM planner and the emitter scan are chained.** Block `i` of
    `X64Stream.ofPlan (buildMachPlan ir cfg)` has its slices chained whenever the planned block
    ends on an operation boundary. -/
theorem ofPlan_slicesChained (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat)
    (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hal : Strides ir ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).startPc.toNat
      ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).endPc.toNat) :
    SlicesChained ir ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i) := by
  rw [ofPlan_block _ i hi] at hal ⊢
  rw [localBlock_startPc, localBlock_endPc] at hal
  have hmem : (buildMachPlan ir cfg).blocks[i]! ∈ (buildMachPlan ir cfg).blocks.toList := by
    rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList hi
  have hbs := buildMachPlan_blockSlices ir cfg _ hmem
  exact slicesChained_localBlock hbs.size_pos (hbs.slicesChained hal)

/-- In program order, the blocks the layout iterates are ordered. -/
theorem ofPlan_blocks_ordered (ir : PackedIrProg) (cfg : CfgSummary) (hnat : cfg.rpoOrder = #[]) (hsize : ir.numSlots < 2 ^ 32)
    {i j : Nat} (hij : i < j) (hj : j < (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size) :
    ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).endPc.toNat ≤
      ((X64Stream.ofPlan (buildMachPlan ir cfg)).block j).startPc.toNat := by
  rw [ofPlan_headers_size] at hj
  rw [ofPlan_block _ i (by omega), ofPlan_block _ j hj, localBlock_startPc, localBlock_endPc]
  exact buildMachPlan_blocks_ordered ir cfg hnat hsize hij hj

/-- **The blocks the layout iterates do not overlap.** -/
theorem ofPlan_blocks_disjoint (ir : PackedIrProg) (cfg : CfgSummary) (hsize : ir.numSlots < 2 ^ 32)
    {i j : Nat} (hij : i ≠ j) (hi : i < (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size)
    (hj : j < (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size) :
    ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).endPc.toNat ≤ ((X64Stream.ofPlan (buildMachPlan ir cfg)).block j).startPc.toNat ∨
    ((X64Stream.ofPlan (buildMachPlan ir cfg)).block j).endPc.toNat ≤ ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).startPc.toNat := by
  rw [ofPlan_headers_size] at hi hj
  rw [ofPlan_block _ i hi, ofPlan_block _ j hj, localBlock_startPc, localBlock_endPc, localBlock_startPc, localBlock_endPc]
  exact buildMachPlan_blocks_disjoint ir cfg hsize hij hi hj

theorem ofPlan_block_lt (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat)
    (hi : i < (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size) :
    ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).startPc.toNat <
      ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).endPc.toNat := by
  rw [ofPlan_headers_size] at hi
  rw [ofPlan_block _ i hi, localBlock_startPc, localBlock_endPc, getElem!_pos _ i hi]
  exact buildMachPlan_block_lt ir cfg _ (Array.getElem_mem_toList hi)

/-- **A block whose first slot is not a window operation or a macro starts with a plain slice**,
    in the plan and in the layout's copy. -/
theorem ofPlan_first_kind (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat)
    (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hk : (sliceOf ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i) 0).kind ≠ .plain) :
    24 ≤ machSlotTag ir ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).startPc.toNat := by
  rw [ofPlan_block _ i hi] at hk ⊢
  rw [localBlock_startPc]
  have hmem : (buildMachPlan ir cfg).blocks[i]! ∈ (buildMachPlan ir cfg).blocks.toList := by
    rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList hi
  have hbs := buildMachPlan_blockSlices ir cfg _ hmem
  have hpos := hbs.size_pos
  obtain ⟨j, N, n, hf⟩ := hbs.slice 0 hpos
  rw [(sliceOf_localBlock _ 0 hpos).2.2.2.2.2] at hk
  have hk' : (sliceOf (buildMachPlan ir cfg).blocks[i]! 0).kind ≠ .plain :=
    fun h => hk ((localSlice_kind_plain _).mpr h)
  have hso : sliceOf (buildMachPlan ir cfg).blocks[i]! 0 = (buildMachPlan ir cfg).blocks[i]!.slices[0]! := by
    simp only [sliceOf, isEmpty_false hpos, Bool.false_eq_true, ↓reduceIte]
  rw [hso] at hk'
  have := hf.kind hk'
  rw [hbs.first] at this
  exact this

#trjitt_verify_axioms Reach.Strides.tail
#trjitt_verify_axioms decodeSlot_meta
#trjitt_verify_axioms buildGuardedSliceLoop_spec
#trjitt_verify_axioms buildSlicesOuterLoop_spec
#trjitt_verify_axioms BlockSlices.slice
#trjitt_verify_axioms BlockSlices.first
#trjitt_verify_axioms BlockSlices.last_end
#trjitt_verify_axioms BlockSlices.slicesChained
#trjitt_verify_axioms buildMachPlan_blockSlices
#trjitt_verify_axioms buildMachPlan_slicesChained
#trjitt_verify_axioms buildMachPlan_blocks_ordered
#trjitt_verify_axioms buildMachPlan_blocks_disjoint
#trjitt_verify_axioms buildMachPlan_startPc_inj
#trjitt_verify_axioms ofPlan_block
#trjitt_verify_axioms sliceOf_localBlock
#trjitt_verify_axioms ofPlan_slicesChained
#trjitt_verify_axioms ofPlan_blocks_disjoint
#trjitt_verify_axioms ofPlan_first_kind
#trjitt_verify_axioms BlockSlices.sliceOf_facts
#trjitt_verify_axioms localBlock_slices

end Trjitt.Backend.MachPlanSliceProofs
