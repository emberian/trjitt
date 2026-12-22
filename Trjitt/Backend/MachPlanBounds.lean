import Trjitt.AxiomGate
import Trjitt.Backend.MachPlan
import Trjitt.Backend.VerifiedTarget

/-!
# Compute-charge bounds of the block planner (`Trjitt.Backend.MachPlanBounds`)

`buildMachPlan` gives every `MachBlock` a `blockMaxCu` and every `MachSlice` a
`cuConsumedBefore` and a `sliceCu`. These 32-bit words are truncations of `blockCuSum`,
the sum of `IrOpView.maxCu` over the op starts of a slot range:

- `buildMachPlan_blockMaxCu_eq`, `buildMachPlan_slice_cu_eq`: the exact values, for every plan.
- `blockCuSum_le_255`, `blockCuSum_le_16`, `blockCuSum_nop255`: the sum against the range length.
- `buildMachPlan_blockMaxCu_nop255`: the truncation is reached by long `.nop 255` blocks.
- `buildMachPlan_cu_toNat`, `buildMachPlan_cu_lt`, `CanonicalPlanWf.cu_lt`: no truncation and
  values below `2^31` once `255 * ir.numSlots < 2^31`.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf
open Trjitt.Ir

/-! ## Raw slot words against the decoded view -/

theorem rawLoAt_eq_getSlotRaw (ir : PackedIrProg) (pc : Nat) :
    rawLoAt ir pc = (ir.getSlotRaw pc).1 := by
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold rawLoAt PackedIrProg.getSlotRawFast
  dsimp only
  split <;> rfl

private theorem u8_ge_29 (t : UInt8)
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (h3 : t ≠ 3) (h4 : t ≠ 4) (h5 : t ≠ 5) (h6 : t ≠ 6)
    (h7 : t ≠ 7) (h8 : t ≠ 8) (h9 : t ≠ 9) (h10 : t ≠ 10) (h11 : t ≠ 11) (h12 : t ≠ 12)
    (h13 : t ≠ 13) (h14 : t ≠ 14) (h15 : t ≠ 15) (h16 : t ≠ 16) (h17 : t ≠ 17) (h18 : t ≠ 18)
    (h19 : t ≠ 19) (h20 : t ≠ 20) (h21 : t ≠ 21) (h22 : t ≠ 22) (h23 : t ≠ 23) (h24 : t ≠ 24)
    (h25 : t ≠ 25) (h26 : t ≠ 26) (h27 : t ≠ 27) (h28 : t ≠ 28) : t ≥ 29 := by
  have e : ∀ {k : UInt8}, t ≠ k → ∀ n : Nat, k.toNat = n → t.toNat ≠ n :=
    fun hne n hk heq => hne (UInt8.toNat_inj.mp (heq.trans hk.symm))
  have := e h0 0 rfl; have := e h1 1 rfl; have := e h2 2 rfl; have := e h3 3 rfl
  have := e h4 4 rfl; have := e h5 5 rfl; have := e h6 6 rfl; have := e h7 7 rfl
  have := e h8 8 rfl; have := e h9 9 rfl; have := e h10 10 rfl; have := e h11 11 rfl
  have := e h12 12 rfl; have := e h13 13 rfl; have := e h14 14 rfl; have := e h15 15 rfl
  have := e h16 16 rfl; have := e h17 17 rfl; have := e h18 18 rfl; have := e h19 19 rfl
  have := e h20 20 rfl; have := e h21 21 rfl; have := e h22 22 rfl; have := e h23 23 rfl
  have := e h24 24 rfl; have := e h25 25 rfl; have := e h26 26 rfl; have := e h27 27 rfl
  have := e h28 28 rfl
  rw [ge_iff_le, UInt8.le_iff_toNat_le]
  show 29 ≤ t.toNat
  omega

theorem rawStrideOf_decodeSlot (lo hi : UInt64) :
    rawStrideOf lo = (IrOpView.decodeSlot lo hi).slotStride := by
  unfold rawStrideOf IrOpView.decodeSlot
  dsimp only
  generalize IrOpView.byte0 lo = tag
  show (fun t : UInt8 =>
      if (t == 6 || t == 28) = true then 2
      else if t ≥ 29 then
        if ((IrOpView.byte2 lo).toNat == 0) = true then 1 else (IrOpView.byte2 lo).toNat
      else 1) tag = _
  generalize hf : (fun t : UInt8 =>
      if (t == 6 || t == 28) = true then 2
      else if t ≥ 29 then
        if ((IrOpView.byte2 lo).toNat == 0) = true then 1 else (IrOpView.byte2 lo).toNat
      else 1) = f
  split
  all_goals subst hf
  all_goals first | rfl | skip
  have hge : tag ≥ 29 := u8_ge_29 tag (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption)
  have h6 : (tag == 6) = false := beq_false_of_ne (by assumption)
  have h28 : (tag == 28) = false := beq_false_of_ne (by assumption)
  simp only [h6, h28, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hge, IrOpView.slotStride]

theorem rawMaxCuOf_decodeSlot (lo hi : UInt64) :
    rawMaxCuOf lo = (IrOpView.decodeSlot lo hi).maxCu := by
  unfold rawMaxCuOf IrOpView.decodeSlot machDecodeMacroCu
  dsimp only
  generalize IrOpView.byte0 lo = tag
  show (fun t : UInt8 =>
      if (t == 19) = true then
        if (IrOpView.byte1 lo == 0) = true then 1 else (IrOpView.byte1 lo).toNat
      else if (t == 28) = true then 2
      else if t ≥ 29 then
        max (IrOpView.decodeMacroCu (IrOpView.byte3 lo &&& 0x0F))
          (IrOpView.decodeMacroCu (IrOpView.byte3 lo >>> 4))
      else 1) tag = _
  generalize hf : (fun t : UInt8 =>
      if (t == 19) = true then
        if (IrOpView.byte1 lo == 0) = true then 1 else (IrOpView.byte1 lo).toNat
      else if (t == 28) = true then 2
      else if t ≥ 29 then
        max (IrOpView.decodeMacroCu (IrOpView.byte3 lo &&& 0x0F))
          (IrOpView.decodeMacroCu (IrOpView.byte3 lo >>> 4))
      else 1) = f
  split
  all_goals subst hf
  all_goals first | rfl | skip
  have hge : tag ≥ 29 := u8_ge_29 tag (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption)
  have h19 : (tag == 19) = false := beq_false_of_ne (by assumption)
  have h28 : (tag == 28) = false := beq_false_of_ne (by assumption)
  simp only [h19, h28, Bool.false_eq_true, ↓reduceIte, hge, IrOpView.maxCu]

theorem rawStrideOf_rawLoAt (ir : PackedIrProg) (pc : Nat) :
    rawStrideOf (rawLoAt ir pc) = (ir.getSlot pc).slotStride := by
  rw [rawLoAt_eq_getSlotRaw]
  unfold PackedIrProg.getSlot
  cases ir.getSlotRaw pc with
  | mk lo hi => exact rawStrideOf_decodeSlot lo hi

theorem rawMaxCuOf_rawLoAt (ir : PackedIrProg) (pc : Nat) :
    rawMaxCuOf (rawLoAt ir pc) = (ir.getSlot pc).maxCu := by
  rw [rawLoAt_eq_getSlotRaw]
  unfold PackedIrProg.getSlot
  cases ir.getSlotRaw pc with
  | mk lo hi => exact rawMaxCuOf_decodeSlot lo hi

theorem getSlot_directView (ir : PackedIrProg) (pc : Nat) :
    (Reach.directView ir).getSlot pc = ir.getSlot pc := rfl

/-! ## Per-op charge bounds -/

theorem maxCu_le_255 (op : IrOpView) : op.maxCu ≤ 255 := by
  cases op with
  | nop c =>
    have := c.toNat_lt
    simp only [IrOpView.maxCu]
    split <;> omega
  | macroOp k sp cuT cuA r0 r1 r2 r3 a0 a1 =>
    have := cuT.toNat_lt
    have := cuA.toNat_lt
    simp only [IrOpView.maxCu, IrOpView.decodeMacroCu]
    exact Nat.max_le.mpr ⟨by split <;> omega, by split <;> omega⟩
  | _ => simp [IrOpView.maxCu]

private theorem u8_and15_le (x : UInt8) : (x &&& 0x0F).toNat ≤ 15 := by
  rw [UInt8.toNat_and]
  exact Nat.and_le_right

private theorem u8_shr4_le (x : UInt8) : (x >>> 4).toNat ≤ 15 := by
  have := x.toNat_lt
  rw [UInt8.toNat_shiftRight]
  show x.toNat >>> 4 ≤ 15
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem decodeSlot_maxCu_le_16 (lo hi : UInt64)
    (h : ∀ c, IrOpView.decodeSlot lo hi = .nop c → c.toNat ≤ 16) :
    (IrOpView.decodeSlot lo hi).maxCu ≤ 16 := by
  revert h
  unfold IrOpView.decodeSlot
  dsimp only
  generalize IrOpView.byte0 lo = tag
  split
  all_goals intro h
  all_goals first | (show (1 : Nat) ≤ 16; decide) | (show (2 : Nat) ≤ 16; decide) | skip
  · have := h _ rfl
    simp only [IrOpView.maxCu]
    split <;> omega
  · have := u8_and15_le (IrOpView.byte3 lo)
    have := u8_shr4_le (IrOpView.byte3 lo)
    simp only [IrOpView.maxCu, IrOpView.decodeMacroCu]
    exact Nat.max_le.mpr ⟨by split <;> omega, by split <;> omega⟩

/-! ## The charged walk -/

/-- Sum of `maxCu` over the op starts met walking `[cur, endPc)` by `slotStride`. -/
def blockCuSum (ir : PackedIrProg) (cur endPc : Nat) : Nat :=
  if _h : cur < endPc then
    (ir.getSlot cur).maxCu + blockCuSum ir (cur + (ir.getSlot cur).slotStride) endPc
  else 0
termination_by endPc - cur
decreasing_by
  have := (ir.getSlot cur).slotStride_pos
  omega

theorem blockCuSum_of_lt (ir : PackedIrProg) {cur endPc : Nat} (h : cur < endPc) :
    blockCuSum ir cur endPc =
      (ir.getSlot cur).maxCu + blockCuSum ir (cur + (ir.getSlot cur).slotStride) endPc := by
  rw [blockCuSum]
  simp only [h, ↓reduceDIte]

theorem blockCuSum_of_ge (ir : PackedIrProg) {cur endPc : Nat} (h : endPc ≤ cur) :
    blockCuSum ir cur endPc = 0 := by
  rw [blockCuSum]
  simp only [Nat.not_lt.mpr h, ↓reduceDIte]

theorem sumBlockMaxCuLoop_eq (ir : PackedIrProg) :
    ∀ (fuel cur endPc acc : Nat), endPc - cur ≤ fuel →
      sumBlockMaxCuLoop ir fuel cur endPc acc = acc + blockCuSum ir cur endPc
  | 0, cur, endPc, acc, h => by
    rw [blockCuSum_of_ge ir (by omega)]
    rfl
  | fuel + 1, cur, endPc, acc, h => by
    unfold sumBlockMaxCuLoop
    split
    · rename_i hlt
      dsimp only
      have hpos := (ir.getSlot cur).slotStride_pos
      rw [rawStrideOf_rawLoAt, rawMaxCuOf_rawLoAt,
        sumBlockMaxCuLoop_eq ir fuel _ endPc _ (by omega), blockCuSum_of_lt ir hlt]
      omega
    · rw [blockCuSum_of_ge ir (by omega)]
      rfl

private theorem pack_toNat (a b : UInt32) :
    ((a.toUInt64 <<< 32) ||| b.toUInt64).toNat = a.toNat * 2 ^ 32 + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  show a.toNat <<< 32 % 2 ^ 64 ||| b.toNat = _
  have h1 : a.toNat <<< 32 % 2 ^ 64 = a.toNat <<< 32 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

private theorem unpack_hi (a b : UInt32) :
    (((a.toUInt64 <<< 32) ||| b.toUInt64) >>> 32).toUInt32 = a := by
  apply UInt32.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, pack_toNat]
  show ((a.toNat * 2 ^ 32 + b.toNat) >>> 32) % 2 ^ 32 = a.toNat
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem unpack_lo (a b : UInt32) :
    ((a.toUInt64 <<< 32) ||| b.toUInt64).toUInt32 = b := by
  apply UInt32.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_toUInt32, pack_toNat]
  omega

private theorem push_last (a : Array MachSlice) (s : MachSlice) :
    (a.push s)[(a.push s).size - 1]! = s := by
  simp

private theorem sliceEnd_toNat (endPc : UInt32) (j : Nat) :
    (if j < endPc.toNat then j.toUInt32 else endPc).toNat = min j endPc.toNat := by
  have := endPc.toNat_lt
  split
  · show j % 2 ^ 32 = _
    omega
  · omega

private theorem nat_add_toUInt32 (a b : Nat) : (a + b).toUInt32 = a.toUInt32 + b.toUInt32 :=
  UInt32.eq_of_toBitVec_eq (BitVec.ofNat_add a b)

private theorem toUInt32_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  show n % 2 ^ 32 = n
  exact Nat.mod_eq_of_lt h

/-! ## Restart points of the walk -/

/-- The walk from `a` passes through `mid`: for every end `c` in `[mid, ep]` the charge
    from `a` is the charge up to `mid` plus the charge from `mid`. -/
def CuSplit (ir : PackedIrProg) (a mid ep : Nat) : Prop :=
  mid ≤ ep ∧
    ∀ c, mid ≤ c → c ≤ ep → blockCuSum ir a c = blockCuSum ir a mid + blockCuSum ir mid c

theorem CuSplit.self (ir : PackedIrProg) {a ep : Nat} (h : a ≤ ep) : CuSplit ir a a ep :=
  ⟨h, fun c _ _ => by rw [blockCuSum_of_ge ir (Nat.le_refl a), Nat.zero_add]⟩

theorem CuSplit.init (ir : PackedIrProg) (a ep : Nat) : CuSplit ir a (min a ep) ep := by
  by_cases h : a ≤ ep
  · rw [Nat.min_eq_left h]
    exact CuSplit.self ir h
  · rw [Nat.min_eq_right (by omega)]
    refine ⟨Nat.le_refl _, fun c hc hce => ?_⟩
    have hc' : c = ep := by omega
    subst hc'
    rw [blockCuSum_of_ge ir (Nat.le_refl c), Nat.add_zero]

theorem CuSplit.step {ir : PackedIrProg} {a j ep : Nat} (h : CuSplit ir a j ep) (hj : j < ep) :
    CuSplit ir a (min (j + (ir.getSlot j).slotStride) ep) ep ∧
      blockCuSum ir a (min (j + (ir.getSlot j).slotStride) ep) =
        blockCuSum ir a j + (ir.getSlot j).maxCu := by
  have hpos := (ir.getSlot j).slotStride_pos
  obtain ⟨s, hs⟩ : ∃ s, (ir.getSlot j).slotStride = s := ⟨_, rfl⟩
  rw [hs] at hpos ⊢
  have hone : ∀ c, j < c → c ≤ ep →
      blockCuSum ir j c = (ir.getSlot j).maxCu + blockCuSum ir (min (j + s) ep) c := by
    intro c hc hce
    rw [blockCuSum_of_lt ir hc, hs]
    by_cases hle : j + s ≤ ep
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), blockCuSum_of_ge ir (show c ≤ j + s by omega),
        blockCuSum_of_ge ir hce]
  have hmid : blockCuSum ir a (min (j + s) ep) = blockCuSum ir a j + (ir.getSlot j).maxCu := by
    rw [h.2 (min (j + s) ep) (by omega) (by omega), hone (min (j + s) ep) (by omega) (by omega),
      blockCuSum_of_ge ir (Nat.le_refl (min (j + s) ep)), Nat.add_zero]
  refine ⟨⟨by omega, fun c hc hce => ?_⟩, hmid⟩
  rw [hmid, h.2 c (by omega) hce, hone c (by omega) hce]
  omega

theorem CuSplit.trans {ir : PackedIrProg} {a m e ep : Nat} (h1 : CuSplit ir a m ep)
    (h2 : CuSplit ir m e ep) (hme : m ≤ e) :
    CuSplit ir a e ep ∧ blockCuSum ir a e = blockCuSum ir a m + blockCuSum ir m e := by
  have he : blockCuSum ir a e = blockCuSum ir a m + blockCuSum ir m e := h1.2 e hme h2.1
  refine ⟨⟨h2.1, fun c hc hce => ?_⟩, he⟩
  rw [he, h1.2 c (by omega) hce, h2.2 c hc hce]
  omega

/-! ## Slice scanners -/

/-- State of a slice scan that started at `st`, has reached `j`, and has charged `slCu`. -/
structure WalkInv (ir : PackedIrProg) (endPc : UInt32) (st j : Nat) (slCu : UInt32) : Prop where
  lt : st < min j endPc.toNat
  cu : slCu = (blockCuSum ir st (min j endPc.toNat)).toUInt32
  split : CuSplit ir st (min j endPc.toNat) endPc.toNat

theorem WalkInv.start (ir : PackedIrProg) (endPc : UInt32) {st : Nat} (hst : st < endPc.toNat) :
    WalkInv ir endPc st (st + rawStrideOf (rawLoAt ir st)) (rawMaxCuOf (rawLoAt ir st)).toUInt32 := by
  rw [rawStrideOf_rawLoAt, rawMaxCuOf_rawLoAt]
  have hpos := (ir.getSlot st).slotStride_pos
  have h := (CuSplit.self ir (Nat.le_of_lt hst)).step hst
  refine ⟨by omega, ?_, h.1⟩
  rw [h.2, blockCuSum_of_ge ir (Nat.le_refl st), Nat.zero_add]

theorem WalkInv.step {ir : PackedIrProg} {endPc : UInt32} {st j : Nat} {slCu : UInt32}
    (h : WalkInv ir endPc st j slCu) (hj : j < endPc.toNat) :
    WalkInv ir endPc st (j + rawStrideOf (rawLoAt ir j))
      (slCu + (rawMaxCuOf (rawLoAt ir j)).toUInt32) := by
  rw [rawStrideOf_rawLoAt, rawMaxCuOf_rawLoAt]
  have hpos := (ir.getSlot j).slotStride_pos
  have hmin : min j endPc.toNat = j := Nat.min_eq_left (Nat.le_of_lt hj)
  obtain ⟨hlt, hcu, hsp⟩ := h
  rw [hmin] at hlt hcu hsp
  have h' := hsp.step hj
  refine ⟨by omega, ?_, h'.1⟩
  rw [h'.2, hcu, nat_add_toUInt32]

/-- A slice starting at `st` with `before` charged ahead of it: its own charge is the walk
    over `[st, s.endPc)`, and its end is a restart point of the walk from `st`. -/
structure SliceCuOk (ir : PackedIrProg) (endPc : UInt32) (st : Nat) (before : UInt32)
    (s : MachSlice) : Prop where
  start_eq : s.startPc.toNat = st
  before_eq : s.cuConsumedBefore = before
  start_lt : st < s.endPc.toNat
  cu_eq : s.sliceCu = (blockCuSum ir st s.endPc.toNat).toUInt32
  split : CuSplit ir st s.endPc.toNat endPc.toNat

theorem SliceCuOk.of_inv {ir : PackedIrProg} {endPc : UInt32} {st j : Nat}
    {slStartPc slCu : UInt32} (hst : slStartPc.toNat = st) (h : WalkInv ir endPc st j slCu)
    (before : UInt32) (kind : SliceKind) :
    SliceCuOk ir endPc st before
      ⟨slStartPc, if j < endPc.toNat then j.toUInt32 else endPc, before, slCu, kind⟩ := by
  refine ⟨hst, rfl, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals rw [sliceEnd_toNat]
  · exact h.lt
  · exact h.cu
  · exact h.split

/-- `arr` is `sls` with one more slice, and that slice satisfies `SliceCuOk`. -/
def PushesOk (ir : PackedIrProg) (endPc : UInt32) (st : Nat) (before : UInt32)
    (sls arr : Array MachSlice) : Prop :=
  ∃ s, arr = sls.push s ∧ SliceCuOk ir endPc st before s

theorem finishGuardedSlicePush_ok {ir : PackedIrProg} {endPc : UInt32} {st jCur : Nat}
    {slStartPc slCuBefore slCu myDeopt : UInt32} {sls : Array MachSlice}
    {g0Ws : UInt8} {g0Wr : Bool} {g0Base : Reg} {g0Min : Int32} {g0Span : UInt32}
    {hasG1 : Bool} {g1Ws : UInt8} {g1Wr : Bool} {g1Base : Reg} {g1Min : Int32} {g1Span : UInt32}
    {clob0 clob1 : Bool}
    (hst : slStartPc.toNat = st) (h : WalkInv ir endPc st jCur slCu) :
    PushesOk ir endPc st slCuBefore sls
      (finishGuardedSlicePush endPc.toNat endPc jCur slStartPc slCuBefore slCu myDeopt sls
        g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1) := by
  unfold finishGuardedSlicePush
  dsimp only
  exact ⟨_, rfl, SliceCuOk.of_inv hst h _ _⟩

set_option maxHeartbeats 1000000 in
theorem buildGuardedSliceLoop_ok (ir : PackedIrProg) (endPc : UInt32) (st : Nat)
    (slStartPc slCuBefore myDeopt : UInt32) (sls : Array MachSlice)
    (hst : slStartPc.toNat = st) :
    ∀ (innerFuel jCur : Nat)
      (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32) (g0Explicit : Bool)
      (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
      (g1Explicit : Bool) (writtenMask : UInt16) (clob0 clob1 : Bool) (slCu : UInt32),
      WalkInv ir endPc st jCur slCu →
      PushesOk ir endPc st slCuBefore sls
        (buildGuardedSliceLoop ir endPc.toNat endPc slStartPc slCuBefore myDeopt sls
          innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
          hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu) := by
  intro innerFuel
  induction innerFuel with
  | zero =>
    intro jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit hasG1 g1Ws g1Wr g1Base g1Min g1Span
      g1Explicit writtenMask clob0 clob1 slCu hinv
    exact finishGuardedSlicePush_ok hst hinv
  | succ innerFuel ih =>
    intro jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit hasG1 g1Ws g1Wr g1Base g1Min g1Span
      g1Explicit writtenMask clob0 clob1 slCu hinv
    unfold buildGuardedSliceLoop
    dsimp +zetaHave only
    split
    · rename_i hj
      have hstep := hinv.step hj
      split
      · exact finishGuardedSlicePush_ok hst hinv
      · split
        · split
          · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep
          · exact finishGuardedSlicePush_ok hst hinv
        · split
          · exact finishGuardedSlicePush_ok hst hinv
          · apply fastWinInfoRawCPS_prop (PushesOk ir endPc st slCuBefore sls)
            · intro a b c d e
              split
              · split
                · split
                  · exact finishGuardedSlicePush_ok hst hstep
                  · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep
                · exact finishGuardedSlicePush_ok hst hinv
              · split
                · split
                  · split
                    · exact finishGuardedSlicePush_ok hst hstep
                    · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep
                  · exact finishGuardedSlicePush_ok hst hinv
                · split
                  · split
                    · exact finishGuardedSlicePush_ok hst hstep
                    · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep
                  · exact finishGuardedSlicePush_ok hst hinv
            · split
              · exact finishGuardedSlicePush_ok hst hinv
              · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep
    · exact finishGuardedSlicePush_ok hst hinv

theorem buildPlainSliceLoop_ok (ir : PackedIrProg) (endPc : UInt32) (st : Nat) :
    ∀ (innerFuel jCur : Nat) (slCu : UInt32), WalkInv ir endPc st jCur slCu →
      ∃ (j : Nat) (cu : UInt32),
        buildPlainSliceLoop ir endPc.toNat endPc innerFuel jCur slCu =
          ((if j < endPc.toNat then j.toUInt32 else endPc).toUInt64 <<< 32) ||| cu.toUInt64 ∧
        WalkInv ir endPc st j cu
  | 0, jCur, slCu, h => ⟨jCur, slCu, rfl, h⟩
  | innerFuel + 1, jCur, slCu, h => by
    unfold buildPlainSliceLoop
    split
    · rename_i hj
      dsimp only
      split
      · exact ⟨jCur, slCu, by simp only [hj, ↓reduceIte], h⟩
      · exact buildPlainSliceLoop_ok ir endPc st innerFuel _ _ (h.step hj)
    · rename_i hj
      exact ⟨jCur, slCu, by simp only [hj, ↓reduceIte], h⟩

/-! ## Slices of one block -/

/-- Charge facts of a slice `s` of the block that starts at `sp` and ends at `endPc`. -/
structure SliceIn (ir : PackedIrProg) (sp : Nat) (endPc : UInt32) (s : MachSlice) : Prop where
  start_ge : sp ≤ s.startPc.toNat
  start_lt : s.startPc.toNat < s.endPc.toNat
  start_split : CuSplit ir sp s.startPc.toNat endPc.toNat
  end_split : CuSplit ir s.startPc.toNat s.endPc.toNat endPc.toNat
  before_eq : s.cuConsumedBefore = (blockCuSum ir sp s.startPc.toNat).toUInt32
  cu_eq : s.sliceCu = (blockCuSum ir s.startPc.toNat s.endPc.toNat).toUInt32

theorem SliceCuOk.advance {ir : PackedIrProg} {endPc : UInt32} {sp cur : Nat} {before : UInt32}
    {s : MachSlice} (hle : sp ≤ cur) (hsplit : CuSplit ir sp cur endPc.toNat)
    (hbefore : before = (blockCuSum ir sp cur).toUInt32) (hok : SliceCuOk ir endPc cur before s) :
    SliceIn ir sp endPc s ∧ CuSplit ir sp s.endPc.toNat endPc.toNat ∧
      before + s.sliceCu = (blockCuSum ir sp s.endPc.toNat).toUInt32 := by
  obtain ⟨hs, hb, hlt, hcu, hspl⟩ := hok
  subst hs
  have ht := hsplit.trans hspl (Nat.le_of_lt hlt)
  refine ⟨⟨hle, hlt, hsplit, hspl, hb.trans hbefore, hcu⟩, ht.1, ?_⟩
  rw [hbefore, hcu, ← nat_add_toUInt32, ← ht.2]

theorem buildSlicesOuterLoop_ok (ir : PackedIrProg) (endPc : UInt32) (sp : Nat) :
    ∀ (rem cur : Nat) (slCuBefore : UInt32) (sls : Array MachSlice) (deoptId : UInt32),
      sp ≤ cur →
      CuSplit ir sp (min cur endPc.toNat) endPc.toNat →
      slCuBefore = (blockCuSum ir sp (min cur endPc.toNat)).toUInt32 →
      (∀ x ∈ sls.toList, SliceIn ir sp endPc x) →
      ∀ x ∈ (buildSlicesOuterLoop ir endPc.toNat endPc rem cur slCuBefore sls deoptId).1.toList,
        SliceIn ir sp endPc x
  | 0, _, _, _, _, _, _, _, hsls => hsls
  | rem + 1, cur, slCuBefore, sls, deoptId, hle, hsplit, hbefore, hsls => by
    unfold buildSlicesOuterLoop
    split
    · rename_i hcur
      have hmin : min cur endPc.toNat = cur := Nat.min_eq_left (Nat.le_of_lt hcur)
      rw [hmin] at hsplit hbefore
      have hinv0 := WalkInv.start ir endPc hcur
      have hstart : cur.toUInt32.toNat = cur :=
        toUInt32_toNat_of_lt (Nat.lt_trans hcur endPc.toNat_lt)
      have key2 : ∀ (s : MachSlice) (nd : UInt32) (cur' : Nat),
          SliceCuOk ir endPc cur slCuBefore s → min cur' endPc.toNat = s.endPc.toNat →
          ∀ x ∈ (buildSlicesOuterLoop ir endPc.toNat endPc rem cur' (slCuBefore + s.sliceCu)
            (sls.push s) nd).1.toList, SliceIn ir sp endPc x := by
        intro s nd cur' hok hcur'
        have adv := hok.advance hle hsplit hbefore
        have hlt' := hok.start_lt
        apply buildSlicesOuterLoop_ok ir endPc sp rem cur' _ _ nd
        · omega
        · rw [hcur']
          exact adv.2.1
        · rw [hcur']
          exact adv.2.2
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hsls x hx
          · exact adv.1
      have key : ∀ (sls' : Array MachSlice) (nd : UInt32),
          PushesOk ir endPc cur slCuBefore sls sls' →
          ∀ x ∈ (buildSlicesOuterLoop ir endPc.toNat endPc rem
            (sls'[sls'.size - 1]!).endPc.toNat (slCuBefore + (sls'[sls'.size - 1]!).sliceCu)
            sls' nd).1.toList, SliceIn ir sp endPc x := by
        rintro sls' nd ⟨s, rfl, hok⟩
        rw [push_last]
        exact key2 s nd _ hok (Nat.min_eq_left hok.split.1)
      dsimp only
      split
      · exact key2 _ _ _ (SliceCuOk.of_inv hstart hinv0 _ _) (sliceEnd_toNat _ _).symm
      · split
        · refine key _ _ ?_
          split
          · exact finishGuardedSlicePush_ok hstart hinv0
          · exact buildGuardedSliceLoop_ok ir endPc cur _ _ _ _ hstart _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ hinv0
        · apply fastWinInfoRawCPS_prop
            (fun r : Array MachSlice × UInt32 => ∀ x ∈ r.1.toList, SliceIn ir sp endPc x)
          · intro a b c d e
            refine key _ _ ?_
            split
            · exact finishGuardedSlicePush_ok hstart hinv0
            · exact buildGuardedSliceLoop_ok ir endPc cur _ _ _ _ hstart _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ hinv0
          · obtain ⟨j, cu, hpk, hinv⟩ := buildPlainSliceLoop_ok ir endPc cur
              (endPc.toNat - (cur + rawStrideOf (rawLoAt ir cur)))
              (cur + rawStrideOf (rawLoAt ir cur)) _ hinv0
            rw [hpk, unpack_hi, unpack_lo]
            have hok : SliceCuOk ir endPc cur slCuBefore
                ⟨cur.toUInt32, if j < endPc.toNat then j.toUInt32 else endPc, slCuBefore, cu,
                  .plain⟩ := SliceCuOk.of_inv hstart hinv _ _
            exact key2 _ _ _ hok (Nat.min_eq_left hok.split.1)
    · exact hsls

/-! ## Blocks of the plan -/

/-- Charge facts of one planned block. -/
structure BlockCuOk (ir : PackedIrProg) (b : MachBlock) : Prop where
  max_eq : b.blockMaxCu = (blockCuSum ir b.startPc.toNat b.endPc.toNat).toUInt32
  slices : ∀ s ∈ b.slices.toList, SliceIn ir b.startPc.toNat b.endPc s

theorem buildOneMachBlock_cu (ir : PackedIrProg) (cfg : CfgSummary) (cfgIdx : Nat)
    (bid startPc endPc : UInt32) (oocs : Array ColdOocBlockDesc) (faults : Array FaultDesc)
    (nextDeopt : UInt32) :
    BlockCuOk ir (buildOneMachBlock ir cfg cfgIdx bid startPc endPc oocs faults nextDeopt).1 := by
  have hzero : blockCuSum ir startPc.toNat (min startPc.toNat endPc.toNat) = 0 :=
    blockCuSum_of_ge ir (Nat.min_le_left _ _)
  have hsl := buildSlicesOuterLoop_ok ir endPc startPc.toNat (endPc.toNat - startPc.toNat)
    startPc.toNat 0 #[] nextDeopt (Nat.le_refl _) (CuSplit.init ir _ _) (by rw [hzero]; rfl)
    (fun x hx => by simp at hx)
  refine ⟨?_, hsl⟩
  show (sumBlockMaxCuLoop ir (endPc.toNat - startPc.toNat) startPc.toNat endPc.toNat 0).toUInt32 = _
  rw [sumBlockMaxCuLoop_eq ir _ _ _ _ (Nat.le_refl _), Nat.zero_add]
  rfl

theorem buildMachBlocksLoop_cu (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ rem i blks oocs faults nextDeopt,
      (∀ b ∈ blks.toList,
        b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧ BlockCuOk ir b) →
      ∀ b ∈ (buildMachBlocksLoop ir cfg live rem i blks oocs faults nextDeopt).1.toList,
        b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧ BlockCuOk ir b
  | 0, _, _, _, _, _, hblks => hblks
  | rem + 1, i, blks, oocs, faults, nextDeopt, hblks => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · rename_i hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        obtain ⟨⟨⟨hlt, hle⟩, _⟩, _⟩ := hcov
        apply buildMachBlocksLoop_cu ir cfg live rem (i + 1)
        intro b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
        rcases hb with hmem | rfl
        · exact hblks b hmem
        · exact ⟨hlt, hle, buildOneMachBlock_cu ..⟩
      · exact buildMachBlocksLoop_cu ir cfg live rem (i + 1) blks oocs faults nextDeopt hblks
    · exact hblks

theorem buildMachPlan_blocks_cu (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧
        BlockCuOk (Reach.directView ir) b :=
  buildMachBlocksLoop_cu (Reach.directView ir) (directBounds (Reach.directView ir) cfg)
    (Reach.mask ir cfg) _ 0 #[] #[] #[] 0 (fun _ h => by simp at h)

/-! ## The walk against the range length -/

theorem blockCuSum_le_mul (ir : PackedIrProg) (K : Nat) :
    ∀ (n cur endPc : Nat), endPc - cur ≤ n →
      (∀ pc, cur ≤ pc → pc < endPc → (ir.getSlot pc).maxCu ≤ K) →
      blockCuSum ir cur endPc ≤ K * (endPc - cur)
  | 0, cur, endPc, h, _ => by
    rw [blockCuSum_of_ge ir (by omega)]
    exact Nat.zero_le _
  | n + 1, cur, endPc, h, hK => by
    by_cases hlt : cur < endPc
    · have hpos := (ir.getSlot cur).slotStride_pos
      rw [blockCuSum_of_lt ir hlt]
      have ih := blockCuSum_le_mul ir K n (cur + (ir.getSlot cur).slotStride) endPc (by omega)
        (fun pc h1 h2 => hK pc (by omega) h2)
      have h1 := hK cur (Nat.le_refl _) hlt
      calc (ir.getSlot cur).maxCu + blockCuSum ir (cur + (ir.getSlot cur).slotStride) endPc
          ≤ K + K * (endPc - (cur + (ir.getSlot cur).slotStride)) := Nat.add_le_add h1 ih
        _ = K * (endPc - (cur + (ir.getSlot cur).slotStride) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ K * (endPc - cur) := Nat.mul_le_mul_left K (by omega)
    · rw [blockCuSum_of_ge ir (by omega)]
      exact Nat.zero_le _

/-- Every op charges at most 255 and advances at least one slot. -/
theorem blockCuSum_le_255 (ir : PackedIrProg) (cur endPc : Nat) :
    blockCuSum ir cur endPc ≤ 255 * (endPc - cur) :=
  blockCuSum_le_mul ir 255 _ cur endPc (Nat.le_refl _) (fun _ _ _ => maxCu_le_255 _)

theorem getSlot_maxCu_le_16 (ir : PackedIrProg) (pc : Nat)
    (h : ∀ c, ir.getSlot pc = .nop c → c.toNat ≤ 16) : (ir.getSlot pc).maxCu ≤ 16 := by
  revert h
  unfold PackedIrProg.getSlot
  cases ir.getSlotRaw pc with
  | mk lo hi => exact decodeSlot_maxCu_le_16 lo hi

/-- Without a `.nop c` slot of `c > 16` in the range, every op charges at most 16. -/
theorem blockCuSum_le_16 (ir : PackedIrProg) (cur endPc : Nat)
    (h : ∀ pc c, cur ≤ pc → pc < endPc → ir.getSlot pc = .nop c → c.toNat ≤ 16) :
    blockCuSum ir cur endPc ≤ 16 * (endPc - cur) :=
  blockCuSum_le_mul ir 16 _ cur endPc (Nat.le_refl _)
    (fun pc h1 h2 => getSlot_maxCu_le_16 ir pc (fun c hc => h pc c h1 h2 hc))

/-- A range of `.nop 255` slots attains the 255-per-slot bound. -/
theorem blockCuSum_nop255 (ir : PackedIrProg) :
    ∀ (n cur endPc : Nat), endPc - cur ≤ n →
      (∀ pc, cur ≤ pc → pc < endPc → ir.getSlot pc = .nop 255) →
      blockCuSum ir cur endPc = 255 * (endPc - cur)
  | 0, cur, endPc, h, _ => by
    rw [blockCuSum_of_ge ir (by omega)]
    omega
  | n + 1, cur, endPc, h, hnop => by
    by_cases hlt : cur < endPc
    · rw [blockCuSum_of_lt ir hlt, hnop cur (Nat.le_refl _) hlt]
      show 255 + blockCuSum ir (cur + 1) endPc = _
      rw [blockCuSum_nop255 ir n (cur + 1) endPc (by omega) (fun pc h1 h2 => hnop pc (by omega) h2)]
      omega
    · rw [blockCuSum_of_ge ir (by omega)]
      omega

theorem blockCuSum_congr (ir ir' : PackedIrProg) (h : ∀ pc, ir'.getSlot pc = ir.getSlot pc) :
    ∀ (n cur endPc : Nat), endPc - cur ≤ n → blockCuSum ir' cur endPc = blockCuSum ir cur endPc
  | 0, cur, endPc, hn => by
    rw [blockCuSum_of_ge ir (by omega), blockCuSum_of_ge ir' (by omega)]
  | n + 1, cur, endPc, hn => by
    by_cases hlt : cur < endPc
    · have hpos := (ir.getSlot cur).slotStride_pos
      rw [blockCuSum_of_lt ir hlt, blockCuSum_of_lt ir' hlt, h cur,
        blockCuSum_congr ir ir' h n (cur + (ir.getSlot cur).slotStride) endPc (by omega)]
    · rw [blockCuSum_of_ge ir (by omega), blockCuSum_of_ge ir' (by omega)]

/-- `Reach.directView` changes leaders only, so it charges like the program itself. -/
theorem blockCuSum_directView (ir : PackedIrProg) :
    blockCuSum (Reach.directView ir) = blockCuSum ir := by
  funext cur endPc
  exact blockCuSum_congr ir (Reach.directView ir) (fun _ => rfl) _ cur endPc (Nat.le_refl _)

/-! ## The plan's charges -/

/-- `blockMaxCu` is the 32-bit truncation of the planner's own sum, and that sum is
    `blockCuSum` over the block. -/
theorem buildMachPlan_blockMaxCu_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      b.blockMaxCu =
        (sumBlockMaxCuLoop (Reach.directView ir) (b.endPc.toNat - b.startPc.toNat)
          b.startPc.toNat b.endPc.toNat 0).toUInt32 ∧
      sumBlockMaxCuLoop (Reach.directView ir) (b.endPc.toNat - b.startPc.toNat)
          b.startPc.toNat b.endPc.toNat 0 =
        blockCuSum ir b.startPc.toNat b.endPc.toNat := by
  intro b hb
  have h := (buildMachPlan_blocks_cu ir cfg b hb).2.2.max_eq
  have hsum := sumBlockMaxCuLoop_eq (Reach.directView ir) (b.endPc.toNat - b.startPc.toNat)
    b.startPc.toNat b.endPc.toNat 0 (Nat.le_refl _)
  rw [Nat.zero_add] at hsum
  rw [blockCuSum_directView] at hsum h
  exact ⟨by rw [hsum]; exact h, hsum⟩

theorem buildMachPlan_blockMaxCu_toNat (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      b.blockMaxCu.toNat = blockCuSum ir b.startPc.toNat b.endPc.toNat % 2 ^ 32 := by
  intro b hb
  have h := buildMachPlan_blockMaxCu_eq ir cfg b hb
  rw [h.1, h.2]
  rfl

/-- A block made only of `.nop 255` slots stores `255 * length` reduced modulo `2^32`:
    8421505 such slots give a value of at least `2^31`, and 16843010 give 254. -/
theorem buildMachPlan_blockMaxCu_nop255 (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      (∀ pc, b.startPc.toNat ≤ pc → pc < b.endPc.toNat → ir.getSlot pc = .nop 255) →
      b.blockMaxCu.toNat = 255 * (b.endPc.toNat - b.startPc.toNat) % 2 ^ 32 := by
  intro b hb hnop
  rw [buildMachPlan_blockMaxCu_toNat ir cfg b hb,
    blockCuSum_nop255 ir _ b.startPc.toNat b.endPc.toNat (Nat.le_refl _) hnop]

/-- Each slice lies inside its block, `cuConsumedBefore` and `sliceCu` are the truncated
    charges of the part before the slice and of the slice, and the three parts add up to
    the block's charge. -/
theorem buildMachPlan_slice_cu_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ s ∈ b.slices.toList,
      b.startPc.toNat ≤ s.startPc.toNat ∧ s.startPc.toNat < s.endPc.toNat ∧
      s.endPc.toNat ≤ b.endPc.toNat ∧
      s.cuConsumedBefore = (blockCuSum ir b.startPc.toNat s.startPc.toNat).toUInt32 ∧
      s.sliceCu = (blockCuSum ir s.startPc.toNat s.endPc.toNat).toUInt32 ∧
      blockCuSum ir b.startPc.toNat s.startPc.toNat +
          blockCuSum ir s.startPc.toNat s.endPc.toNat +
          blockCuSum ir s.endPc.toNat b.endPc.toNat =
        blockCuSum ir b.startPc.toNat b.endPc.toNat := by
  intro b hb s hs
  obtain ⟨hge, hlt, hss, hes, hbe, hcu⟩ := (buildMachPlan_blocks_cu ir cfg b hb).2.2.slices s hs
  unfold CuSplit at hss hes
  rw [blockCuSum_directView] at hss hes hbe hcu
  have h1 := hss.2 b.endPc.toNat hss.1 (Nat.le_refl _)
  have h2 := hes.2 b.endPc.toNat hes.1 (Nat.le_refl _)
  exact ⟨hge, hlt, hes.1, hbe, hcu, by omega⟩

/-- Every block is a nonempty range inside the program, so its charge is at most
    255 per slot. -/
theorem buildMachPlan_blockCuSum_le (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧
      blockCuSum ir b.startPc.toNat b.endPc.toNat ≤ 255 * (b.endPc.toNat - b.startPc.toNat) ∧
      blockCuSum ir b.startPc.toNat b.endPc.toNat ≤ 255 * ir.numSlots := by
  intro b hb
  obtain ⟨hlt, hle, _⟩ := buildMachPlan_blocks_cu ir cfg b hb
  have h := blockCuSum_le_255 ir b.startPc.toNat b.endPc.toNat
  exact ⟨hlt, hle, h, Nat.le_trans h (Nat.mul_le_mul_left 255 (by omega))⟩

/-- A block whose charge fits 32 bits stores it, and its slices' charges, untruncated. -/
theorem buildMachPlan_cu_toNat (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      blockCuSum ir b.startPc.toNat b.endPc.toNat < 2 ^ 32 →
      b.blockMaxCu.toNat = blockCuSum ir b.startPc.toNat b.endPc.toNat ∧
      ∀ s ∈ b.slices.toList,
        s.cuConsumedBefore.toNat = blockCuSum ir b.startPc.toNat s.startPc.toNat ∧
        s.sliceCu.toNat = blockCuSum ir s.startPc.toNat s.endPc.toNat ∧
        s.cuConsumedBefore.toNat + s.sliceCu.toNat ≤ b.blockMaxCu.toNat := by
  intro b hb h32
  have hmax := buildMachPlan_blockMaxCu_eq ir cfg b hb
  have hbm : b.blockMaxCu.toNat = blockCuSum ir b.startPc.toNat b.endPc.toNat := by
    rw [hmax.1, hmax.2]
    exact toUInt32_toNat_of_lt h32
  refine ⟨hbm, fun s hs => ?_⟩
  obtain ⟨_, _, _, hbe, hcu, hsum⟩ := buildMachPlan_slice_cu_eq ir cfg b hb s hs
  have e1 : s.cuConsumedBefore.toNat = blockCuSum ir b.startPc.toNat s.startPc.toNat := by
    rw [hbe]
    exact toUInt32_toNat_of_lt (by omega)
  have e2 : s.sliceCu.toNat = blockCuSum ir s.startPc.toNat s.endPc.toNat := by
    rw [hcu]
    exact toUInt32_toNat_of_lt (by omega)
  exact ⟨e1, e2, by omega⟩

theorem cu_size_iff (n : Nat) : 255 * n < 2 ^ 31 ↔ n ≤ 8421504 := by omega

theorem cu_size_of_lt_two_pow_23 {n : Nat} (h : n < 2 ^ 23) : 255 * n < 2 ^ 31 := by omega

/-- For a program of at most 8421504 slots, every `blockMaxCu`, `cuConsumedBefore` and
    `sliceCu` of the plan is the untruncated charge and is below `2^31`. -/
theorem buildMachPlan_cu_lt (ir : PackedIrProg) (cfg : CfgSummary)
    (hsz : 255 * ir.numSlots < 2 ^ 31) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList,
      b.blockMaxCu.toNat = blockCuSum ir b.startPc.toNat b.endPc.toNat ∧
      b.blockMaxCu.toNat < 2 ^ 31 ∧
      ∀ s ∈ b.slices.toList,
        s.cuConsumedBefore.toNat = blockCuSum ir b.startPc.toNat s.startPc.toNat ∧
        s.sliceCu.toNat = blockCuSum ir s.startPc.toNat s.endPc.toNat ∧
        s.cuConsumedBefore.toNat + s.sliceCu.toNat ≤ b.blockMaxCu.toNat ∧
        s.cuConsumedBefore.toNat < 2 ^ 31 := by
  intro b hb
  have hle := (buildMachPlan_blockCuSum_le ir cfg b hb).2.2.2
  have h := buildMachPlan_cu_toNat ir cfg b hb (by omega)
  refine ⟨h.1, by omega, fun s hs => ?_⟩
  have hs' := h.2 s hs
  exact ⟨hs'.1, hs'.2.1, hs'.2.2, by omega⟩

theorem CanonicalPlanWf.cu_exact {S : PackedSemantics} {ir : PackedIrProg} {plan : MachPlan}
    (h : CanonicalPlanWf S ir plan) (hsz : 255 * ir.numSlots < 2 ^ 31) :
    ∀ b ∈ plan.blocks.toList,
      b.blockMaxCu.toNat = blockCuSum ir b.startPc.toNat b.endPc.toNat ∧
      b.blockMaxCu.toNat < 2 ^ 31 ∧
      ∀ s ∈ b.slices.toList,
        s.cuConsumedBefore.toNat = blockCuSum ir b.startPc.toNat s.startPc.toNat ∧
        s.sliceCu.toNat = blockCuSum ir s.startPc.toNat s.endPc.toNat ∧
        s.cuConsumedBefore.toNat + s.sliceCu.toNat ≤ b.blockMaxCu.toNat ∧
        s.cuConsumedBefore.toNat < 2 ^ 31 := by
  obtain ⟨cfg, _, rfl⟩ := h.canonical_eq
  exact buildMachPlan_cu_lt ir cfg hsz

theorem CanonicalPlanWf.cu_lt {S : PackedSemantics} {ir : PackedIrProg} {plan : MachPlan}
    (h : CanonicalPlanWf S ir plan) (hsz : 255 * ir.numSlots < 2 ^ 31) :
    ∀ b ∈ plan.blocks.toList,
      b.blockMaxCu.toNat < 2 ^ 31 ∧ ∀ s ∈ b.slices.toList, s.cuConsumedBefore.toNat < 2 ^ 31 :=
  fun b hb =>
    ⟨(h.cu_exact hsz b hb).2.1, fun s hs => ((h.cu_exact hsz b hb).2.2 s hs).2.2.2⟩

#trjitt_verify_axioms rawStrideOf_rawLoAt
#trjitt_verify_axioms rawMaxCuOf_rawLoAt
#trjitt_verify_axioms sumBlockMaxCuLoop_eq
#trjitt_verify_axioms blockCuSum_le_255
#trjitt_verify_axioms blockCuSum_le_16
#trjitt_verify_axioms blockCuSum_nop255
#trjitt_verify_axioms buildMachPlan_blockMaxCu_eq
#trjitt_verify_axioms buildMachPlan_blockMaxCu_toNat
#trjitt_verify_axioms buildMachPlan_blockMaxCu_nop255
#trjitt_verify_axioms buildMachPlan_slice_cu_eq
#trjitt_verify_axioms buildMachPlan_blockCuSum_le
#trjitt_verify_axioms buildMachPlan_cu_toNat
#trjitt_verify_axioms buildMachPlan_cu_lt
#trjitt_verify_axioms CanonicalPlanWf.cu_exact
#trjitt_verify_axioms CanonicalPlanWf.cu_lt

end Trjitt.Backend
