import Trjitt.Backend.MachPlanSliceProofs
import Trjitt.Backend.MachPlanBounds
import Trjitt.Backend.X64Meter
import Trjitt.Backend.ReachWords

/-!
# Headers and slices in one walk

`X64Stream.build` sums the units of every block for its header, and its `block` cuts the slices of a block by another walk over the same slots, each time it is
asked. A plain block is known when the scan for its first slice arrives at its end, and that scan has the units already. `buildStored` keeps both results of
one walk: the headers, and the blocks in an array.
-/

namespace Trjitt.Backend.X64StreamWalk

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64Stream Trjitt.Backend.MachPlanSliceProofs

/-- A block with these slices. The last one knows the units in front of it and its own. -/
@[inline] def sliced (bid s e : UInt32) (sls : Array MachSlice) : MachBlock :=
  let last := sls[sls.size - 1]!
  ⟨bid, s, e, last.cuConsumedBefore + last.sliceCu, 0x07ff, 0x07ff, compactSlices s e (sls.map localSlice)⟩

/-- Block `[s, e)`, its units and its slices. -/
def cut (ir : PackedIrProg) (bid s e : UInt32) : MachBlock :=
  let sp := s.toNat
  let ep := e.toNat
  let lo := rawLoAt ir sp
  if IrOpView.byte0 lo < 24 then
    let pc := sp + rawStrideOf lo
    let pk := buildPlainSliceLoop ir ep e (ep - pc) pc (rawMaxCuOf lo).toUInt32
    let stop := (pk >>> 32).toUInt32
    if stop == e then ⟨bid, s, e, pk.toUInt32, 0x07ff, 0x07ff, #[]⟩
    else sliced bid s e (buildSlicesOuterLoop ir ep e (ep - sp - 1) stop.toNat pk.toUInt32 (#[].push ⟨s, stop, 0, pk.toUInt32, .plain⟩) 0).1
  else sliced bid s e (buildSlicesOuterLoop ir ep e (ep - sp) sp 0 #[] 0).1

@[inline] private def localBlockOf (bid s e : UInt32) (xs : Array MachSlice) : MachBlock :=
  let last := xs[xs.size - 1]!
  ⟨bid, s, e, last.cuConsumedBefore + last.sliceCu, 0x07ff, 0x07ff, compactSlices s e xs⟩

private theorem localBlockOf_map (bid s e : UInt32) (xs : Array MachSlice) :
    localBlockOf bid s e (xs.map localSlice) = sliced bid s e xs := by
  unfold localBlockOf sliced
  rw [local_last]
  rfl

/-- An already plain prefix can seed the local array without a second traversal. -/
private def cutLocal (ir : PackedIrProg) (bid s e : UInt32) : MachBlock :=
  let sp := s.toNat
  let ep := e.toNat
  let lo := rawLoAt ir sp
  if IrOpView.byte0 lo < 24 then
    let pc := sp + rawStrideOf lo
    let pk := buildPlainSliceLoop ir ep e (ep - pc) pc (rawMaxCuOf lo).toUInt32
    let stop := (pk >>> 32).toUInt32
    if stop == e then ⟨bid, s, e, pk.toUInt32, 0x07ff, 0x07ff, #[]⟩
    else localBlockOf bid s e (localSlices ir ep e (ep - sp - 1) stop.toNat pk.toUInt32
      (#[].push ⟨s, stop, 0, pk.toUInt32, .plain⟩))
  else localBlockOf bid s e (localSlices ir ep e (ep - sp) sp 0 #[])

@[csimp] private theorem cut_local : cut = cutLocal := by
  funext ir bid s e
  unfold cut cutLocal
  dsimp only
  split
  · split
    · rfl
    · rw [← localBlockOf_map, ← localSlices_eq, Array.map_push, Array.map_empty]
      rfl
  · rw [← localBlockOf_map, ← localSlices_eq, Array.map_empty]

#trjitt_verify_axioms cut_local

/-- The first slice of a block with a plain head. -/
theorem outer_plain (ir : PackedIrProg) (s e : UInt32) (lt : s.toNat < e.toNat) (tag : IrOpView.byte0 (rawLoAt ir s.toNat) < 24) :
    buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat) s.toNat 0 #[] 0 =
      buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat - 1) (plainPrefix ir s e >>> 32).toUInt32.toNat (plainPrefix ir s e).toUInt32
        (#[].push ⟨s, (plainPrefix ir s e >>> 32).toUInt32, 0, (plainPrefix ir s e).toUInt32, .plain⟩) 0 := by
  have hn : e.toNat - s.toNat = (e.toNat - s.toNat - 1) + 1 := by omega
  let t := IrOpView.byte0 (rawLoAt ir s.toNat)
  have ht : t < 24 := tag
  have h24 : (t == 24) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h25 : (t == 25) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h26 : (t == 26) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h27 : (t == 27) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h29 : ¬ t ≥ 29 := by
    intro h
    have h1 : t.toNat < 24 := UInt8.lt_iff_toNat_lt.mp ht
    have h2 : 29 ≤ t.toNat := UInt8.le_iff_toNat_le.mp h
    omega
  simp only [t] at h24 h25 h26 h27 h29
  conv => lhs; rw [hn, buildSlicesOuterLoop]
  simp only [lt, ↓reduceIte, pubkeySliceRaw?, fastWinInfoRawCPS, h29, decide_false, Bool.false_and, h24, h25, h26, h27, Bool.false_eq_true, Bool.false_or,
    UInt32.ofNat_toNat, UInt32.zero_add, plainPrefix]

/-- The units of a block as its header has them. -/
theorem units (ir : PackedIrProg) (s e : UInt32) :
    (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32 = (blockCuSum ir s.toNat e.toNat).toUInt32 := by
  rw [sumBlockMaxCuLoop_eq ir _ _ _ _ (Nat.le_refl _), Nat.zero_add]

theorem last_units (ir : PackedIrProg) (cfg : CfgSummary) (bid s e : UInt32) (lt : s.toNat < e.toNat) :
    let sls := (buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat) s.toNat 0 #[] 0).1
    sls[sls.size - 1]!.cuConsumedBefore + sls[sls.size - 1]!.sliceCu = (blockCuSum ir s.toNat e.toNat).toUInt32 := by
  intro sls
  have B := buildOneMachBlock_blockSlices ir cfg 0 bid s e #[] #[] 0 lt
  have C := buildOneMachBlock_cu ir cfg 0 bid s e #[] #[] 0
  have hpos : 0 < sls.size := B.size_pos
  have hend : sls[sls.size - 1]!.endPc = e := B.last_end
  have hm : sls[sls.size - 1]! ∈ sls.toList := by
    rw [getElem!_pos sls (sls.size - 1) (by omega)]; exact Array.getElem_mem_toList _
  have S : SliceIn ir s.toNat e sls[sls.size - 1]! := C.slices _ hm
  have hs := S.start_split.2 e.toNat S.start_split.1 (Nat.le_refl _)
  rw [S.before_eq, S.cu_eq, hend, hs]
  exact (toUInt32_add _ _).symm

theorem sliced_eq (ir : PackedIrProg) (cfg : CfgSummary) (bid s e : UInt32) (lt : s.toNat < e.toNat) :
    sliced bid s e (buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat) s.toNat 0 #[] 0).1 =
      recover ir ⟨bid, s, e, (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32⟩ := by
  unfold sliced recover
  dsimp only
  rw [last_units ir cfg bid s e lt, units]

/-- **One walk gives the units and the slices.** -/
theorem cut_eq (ir : PackedIrProg) (cfg : CfgSummary) (bid s e : UInt32) (lt : s.toNat < e.toNat) :
    cut ir bid s e = recover ir ⟨bid, s, e, (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32⟩ := by
  unfold cut
  dsimp only
  split
  · rename_i tag
    have hp : buildPlainSliceLoop ir e.toNat e (e.toNat - (s.toNat + rawStrideOf (rawLoAt ir s.toNat))) (s.toNat + rawStrideOf (rawLoAt ir s.toNat))
        (rawMaxCuOf (rawLoAt ir s.toNat)).toUInt32 = plainPrefix ir s e := rfl
    rw [hp]
    split
    · rename_i stop
      rw [recover_eq]
      unfold recoverFast
      simp only [lt, tag, decide_true, Bool.and_self, ↓reduceIte, stop]
      obtain ⟨j, cu, h1, h2⟩ := buildPlainSliceLoop_ok ir e s.toNat (e.toNat - (s.toNat + rawStrideOf (rawLoAt ir s.toNat))) _ _ (WalkInv.start ir e lt)
      rw [hp] at h1
      have hj : min j e.toNat = e.toNat := by
        rw [h1, unpack_hi, beq_iff_eq] at stop
        by_cases g : j < e.toNat
        · rw [ite_eq_left g] at stop
          have := congrArg UInt32.toNat stop
          rw [toNat_toUInt32_of_lt g] at this; omega
        · omega
      have hc : (plainPrefix ir s e).toUInt32 = (blockCuSum ir s.toNat e.toNat).toUInt32 := by
        rw [h1, unpack_lo, h2.cu, hj]
      rw [hc, units]
    · rw [← outer_plain ir s e lt tag]; exact sliced_eq ir cfg bid s e lt
  · exact sliced_eq ir cfg bid s e lt

theorem cost_pos (op : IrOpView) : 1 ≤ op.maxCu := by
  have h : ∀ raw : UInt8, 1 ≤ IrOpView.decodeMacroCu raw := fun raw => by
    unfold IrOpView.decodeMacroCu
    split
    · omega
    · rename_i hne
      have h0 : raw.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
      omega
  unfold IrOpView.maxCu
  split
  · rename_i c
    split
    · omega
    · rename_i hne
      have h0 : c.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
      omega
  · omega
  · exact Nat.le_trans (h _) (Nat.le_max_left _ _)
  · omega

/-- A block that is not empty costs something. -/
theorem units_pos (ir : PackedIrProg) (s e : UInt32) (lt : s.toNat < e.toNat) :
    sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0 > 0 := by
  rw [sumBlockMaxCuLoop_eq ir _ _ _ _ (Nat.le_refl _), blockCuSum_of_lt ir lt]
  have := cost_pos (ir.getSlot s.toNat)
  omega

/-- `X64Stream.collect` with the blocks. -/
def walk (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    Nat → Nat → Array Header → Array Header → Array MachBlock → (Array Header × Array Header) × Array MachBlock
  | 0, _, hs, os, bs => ((hs, os), bs)
  | n + 1, i, hs, os, bs =>
    if i < cfg.blockStart.size && i < cfg.blockEnd.size then
      let s := cfg.blockStart[i]!
      let e := cfg.blockEnd[i]!
      if s.toNat < e.toNat && e.toNat ≤ ir.numSlots && ir.isLeader s.toNat && Reach.keep live s.toNat then
        let b := cut ir hs.size.toUInt32 s e
        let h : Header := ⟨hs.size.toUInt32, s, e, b.blockMaxCu⟩
        walk ir cfg live n (i + 1) (hs.push h) (os.push h) (bs.push b)
      else walk ir cfg live n (i + 1) hs os bs
    else ((hs, os), bs)

theorem walk_eq (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) : ∀ n i hs os,
    walk ir cfg live n i hs os (hs.map (recover ir)) = (collect ir cfg live n i hs os, (collect ir cfg live n i hs os).1.map (recover ir))
  | 0, _, _, _ => rfl
  | n + 1, i, hs, os => by
    rw [walk, collect]
    split
    · dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have lt := h.1.1.1
        rw [cut_eq ir cfg _ _ _ lt, ite_eq_left (units_pos ir _ _ lt)]
        rw [show (recover ir ⟨hs.size.toUInt32, cfg.blockStart[i]!, cfg.blockEnd[i]!, (sumBlockMaxCuLoop ir (cfg.blockEnd[i]!.toNat - cfg.blockStart[i]!.toNat)
          cfg.blockStart[i]!.toNat cfg.blockEnd[i]!.toNat 0).toUInt32⟩).blockMaxCu = (sumBlockMaxCuLoop ir (cfg.blockEnd[i]!.toNat - cfg.blockStart[i]!.toNat)
          cfg.blockStart[i]!.toNat cfg.blockEnd[i]!.toNat 0).toUInt32 from rfl, ← Array.map_push]
        exact walk_eq ir cfg live n (i + 1) _ _
      · exact walk_eq ir cfg live n (i + 1) hs os
    · rfl

/-! ### Where blocks begin -/

@[inline] def leaderByte (b : ByteArray) (k : Nat) : UInt8 := if k < b.size then b.get! k else 0

/-- `directBoundsLoop` with the leader bits of eight slots in a register: `w` holds those from slot `c` on. -/
def scan (b : ByteArray) (total : UInt32) : Nat → UInt64 → UInt8 → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, _, starts, ends => (starts, ends)
  | n + 1, c, w, starts, ends =>
    let w := if c &&& 7 == 0 then leaderByte b (c >>> 3).toNat else w
    if w &&& 1 == 1 then
      let ends := if starts.size > 0 then ends.set! (starts.size - 1) c.toUInt32 else ends
      scan b total n (c + 1) (w >>> 1) (starts.push c.toUInt32) (ends.push total)
    else scan b total n (c + 1) (w >>> 1) starts ends

theorem shift_shift (x : UInt8) {k : Nat} (h : k + 1 < 8) : (x >>> k.toUInt8) >>> 1 = x >>> (k + 1).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have h1 : k.toUInt8.toNat = k := Nat.mod_eq_of_lt (by omega)
  have h2 : (k + 1).toUInt8.toNat = k + 1 := Nat.mod_eq_of_lt (by omega)
  rw [UInt8.toNat_shiftRight, UInt8.toNat_shiftRight, UInt8.toNat_shiftRight, h1, h2, Nat.mod_eq_of_lt (by omega : k < 8), Nat.mod_eq_of_lt h, Nat.shiftRight_add]
  rfl

theorem test_byte (bs : BitSet) (i : Nat) : bs.test i = (leaderByte bs.bytes (i / 8) >>> (i % 8).toUInt8 &&& 1 == 1) := by
  unfold BitSet.test leaderByte
  dsimp only
  split
  · rfl
  · rw [UInt8.zero_shiftRight]; rfl

theorem scan_eq (hot : PackedIrProg) : ∀ (n : Nat) (c : UInt64) (w : UInt8) (starts ends : Array UInt32), c.toNat + n < 2 ^ 64 →
    (c.toNat % 8 ≠ 0 → w = leaderByte hot.leaders.bytes (c.toNat / 8) >>> (c.toNat % 8).toUInt8) →
    scan hot.leaders.bytes hot.numSlots.toUInt32 n c w starts ends = directBoundsLoop hot n c.toNat starts ends
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, c, w, starts, ends, h, hw => by
    have e1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show c.toNat + 1 < _; omega)
    have e2 : c.toUInt32 = c.toNat.toUInt32 := by apply UInt32.toNat_inj.mp; rw [UInt64.toNat_toUInt32]; rfl
    have e3 : (c >>> 3).toNat = c.toNat / 8 := by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have e4 : (c &&& 7).toNat = c.toNat % 8 := by
      rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e5 : (if c &&& 7 == 0 then leaderByte hot.leaders.bytes (c >>> 3).toNat else w) =
        leaderByte hot.leaders.bytes (c.toNat / 8) >>> (c.toNat % 8).toUInt8 := by
      split
      · rename_i g
        have g : c.toNat % 8 = 0 := by rw [← e4, beq_iff_eq.mp g]; rfl
        rw [e3, g]; exact (UInt8.shiftRight_zero).symm
      · rename_i g
        exact hw fun x => g (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e4, x]; rfl)))
    have next : (c + 1).toNat % 8 ≠ 0 → leaderByte hot.leaders.bytes (c.toNat / 8) >>> (c.toNat % 8).toUInt8 >>> 1 =
        leaderByte hot.leaders.bytes ((c + 1).toNat / 8) >>> ((c + 1).toNat % 8).toUInt8 := fun g => by
      rw [e1] at g ⊢
      rw [shift_shift _ (by omega), show (c.toNat + 1) / 8 = c.toNat / 8 by omega, show (c.toNat + 1) % 8 = c.toNat % 8 + 1 by omega]
    rw [scan, directBoundsLoop]
    dsimp only
    rw [e5, show hot.isLeader c.toNat = _ from test_byte hot.leaders c.toNat]
    split
    · rw [scan_eq hot n _ _ _ _ (by omega) next, e1, e2]
    · rw [scan_eq hot n _ _ _ _ (by omega) next, e1]

def bounds (hot : PackedIrProg) (cfg : CfgSummary) : CfgSummary :=
  let r := if hot.numSlots < 0x80000000 then scan hot.leaders.bytes hot.numSlots.toUInt32 hot.numSlots 0 0 #[] #[]
    else directBoundsLoop hot hot.numSlots 0 #[] #[]
  let (starts, ends) := BlockOrder.arrange cfg.rpoOrder r.1 r.2
  { cfg with blockStart := starts, blockEnd := ends, numBlocks := starts.size, liveIn := ByteArray.empty, liveOut := ByteArray.empty }

theorem bounds_eq (hot : PackedIrProg) (cfg : CfgSummary) : bounds hot cfg = directBounds hot cfg := by
  have h : (if hot.numSlots < 0x80000000 then scan hot.leaders.bytes hot.numSlots.toUInt32 hot.numSlots 0 0 #[] #[]
      else directBoundsLoop hot hot.numSlots 0 #[] #[]) = directBoundsLoop hot hot.numSlots 0 #[] #[] := by
    split
    · exact scan_eq hot _ 0 0 _ _ (by show 0 + hot.numSlots < _; omega) fun g => absurd rfl g
    · rfl
  unfold bounds directBounds
  rw [h]

/-! In slot order, every end is the next start. Retain one boundary vector
and one final sentinel. The reordered path still needs both columns. -/

private def edges (b : ByteArray) : Nat → UInt64 → UInt8 → Array UInt32 → Array UInt32
  | 0, _, _, a => a
  | n + 1, c, w, a =>
    let w := if c &&& 7 == 0 then leaderByte b (c >>> 3).toNat else w
    edges b n (c + 1) (w >>> 1) (if w &&& 1 == 1 then a.push c.toUInt32 else a)

private def Adjacent (total : UInt32) (a b : Array UInt32) : Prop :=
  b.size = a.size ∧ ∀ j, j < a.size → b[j]! = (a.push total)[j + 1]!

private theorem push_at_end {a : Array UInt32} {x : UInt32} {j : Nat}
    (e : j = a.size) (h : j < (a.push x).size) : (a.push x)[j] = x := by
  subst j
  exact Array.getElem_push_eq

private theorem adjacent_step {a b : Array UInt32} {total : UInt32} (h : Adjacent total a b) (x : UInt32) :
    Adjacent total (a.push x) ((if a.size > 0 then b.set! (a.size - 1) x else b).push total) := by
  have he := h.1
  let c := if a.size > 0 then b.set! (a.size - 1) x else b
  have hc : c.size = a.size := by
    unfold c
    split <;> simp [Array.set!_eq_setIfInBounds, he]
  change Adjacent total (a.push x) (c.push total)
  refine ⟨by simp only [Array.size_push, hc], fun j hj => ?_⟩
  rw [Array.size_push] at hj
  rw [getElem!_pos _ _ (by rw [Array.size_push, hc]; omega),
      getElem!_pos ((a.push x).push total) _ (by simp only [Array.size_push]; omega)]
  by_cases last : j = a.size
  · subst j
    rw [push_at_end hc.symm, push_at_end (a := a.push x) (by simp)]
  rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by rw [Array.size_push]; omega)]
  have pos : a.size > 0 := by omega
  simp only [c, ite_eq_left pos, Array.set!_eq_setIfInBounds]
  by_cases penult : j + 1 = a.size
  · rw [push_at_end penult]
    have ej : j = a.size - 1 := by omega
    subst j
    rw [Array.getElem_setIfInBounds_self]
  · rw [Array.getElem_setIfInBounds_ne _ (by omega : a.size - 1 ≠ j), Array.getElem_push_lt (by omega)]
    have prev := h.2 j (by omega)
    rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by rw [Array.size_push]; omega),
      Array.getElem_push_lt (by omega)] at prev
    exact prev

private theorem edges_eq (b : ByteArray) (total : UInt32) :
    ∀ n c w a z, Adjacent total a z →
      let r := scan b total n c w a z
      edges b n c w a = r.1 ∧ Adjacent total r.1 r.2 ∧ r.1.size ≤ a.size + n
  | 0, _, _, _, _, h => ⟨rfl, h, Nat.le_refl _⟩
  | n + 1, c, w, a, z, h => by
    dsimp only
    rw [edges, scan]
    dsimp only
    generalize (if c &&& 7 == 0 then leaderByte b (c >>> 3).toNat else w) = v
    split
    · obtain ⟨e, h', size⟩ := edges_eq b total n (c + 1) (v >>> 1) _ _ (adjacent_step h c.toUInt32)
      rw [Array.size_push] at size
      exact ⟨e, h', by omega⟩
    · obtain ⟨e, h', size⟩ := edges_eq b total n (c + 1) (v >>> 1) _ _ h
      exact ⟨e, h', by omega⟩

/-! ### Where an indirect call goes -/

/-- `X64Stream.fill` with the leader bits of eight slots in a register: the bit of slot `c - 1` is the highest of `w`. -/
def interior (leaders slots : ByteArray) : Nat → UInt64 → UInt8 → Array Nat → Array Nat
  | 0, _, _, t => t
  | pc + 1, c, w, t =>
    let c := c - 1
    let w := if c &&& 7 == 7 then leaderByte leaders (c >>> 3).toNat else w
    if w &&& 128 != 0 then interior leaders slots pc c (w <<< 1) t
    else if (FastByteSlab.baReadU64LE slots (c <<< 4).toNat).toUInt8 == 0 then interior leaders slots pc c (w <<< 1) t
    else interior leaders slots pc c (w <<< 1) (t.set! pc (0x100000001 + c).toNat)

/-- Bit `k` of a byte, moved to the top. -/
theorem top_bit : ∀ (k : Fin 8) (x : UInt8), ((x <<< (7 - k.val).toUInt8 &&& 128) != 0) = ((x >>> k.val.toUInt8 &&& 1) == 1) := by
  intro k x
  have h : ∀ (k : Fin 8) (b : BitVec 8), ((UInt8.ofBitVec b <<< (7 - k.val).toUInt8 &&& 128) != 0) = ((UInt8.ofBitVec b >>> k.val.toUInt8 &&& 1) == 1) := by
    decide +kernel
  exact h k x.toBitVec

theorem shl_shl : ∀ (k : Fin 7) (x : UInt8), (x <<< k.val.toUInt8) <<< 1 = x <<< (k.val + 1).toUInt8 := by
  intro k x
  have h : ∀ (k : Fin 7) (b : BitVec 8), (UInt8.ofBitVec b <<< k.val.toUInt8) <<< 1 = UInt8.ofBitVec b <<< (k.val + 1).toUInt8 := by
    decide +kernel
  exact h k x.toBitVec

/-- The test in `X64Stream.fillWords`. -/
def bitOf (b : ByteArray) (c : UInt64) : Bool :=
  let k := (c >>> 3).toNat
  if k < b.size then ((b.get! k >>> (c.toUInt8 &&& 7)) &&& 1) == 1 else false

theorem bitOf_eq (bs : BitSet) (c : UInt64) : bitOf bs.bytes c = bs.test c.toNat := by
  have h1 : (c >>> 3).toNat = c.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : c.toUInt8 &&& 7 = (c.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt64.toNat_toUInt8, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    show _ = c.toNat % 8 % 256
    omega
  unfold bitOf BitSet.test
  simp only [h1, h2]

theorem interior_eq (ir : PackedIrProg) : ∀ (n : Nat) (c : UInt64) (w : UInt8) (t : Array Nat), c.toNat = n → n ≤ 2 ^ 31 → 16 * n ≤ ir.slots.size →
    (n % 8 ≠ 0 → w = leaderByte ir.leaders.bytes (n / 8) <<< (8 - n % 8).toUInt8) →
    interior ir.leaders.bytes ir.slots n c w t = fill ir n t
  | 0, _, _, _, _, _, _, _ => rfl
  | pc + 1, c, w, t, hc, h, hs, hw => by
    have e1 : (c - 1).toNat = pc := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hc]; show 1 ≤ _; omega)), hc]; rfl
    have e2 : ((c - 1) <<< 4).toNat = 16 * pc := by
      rw [UInt64.toNat_shiftLeft, e1, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have e3 : ((c - 1) >>> 3).toNat = pc / 8 := by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, e1]; rfl
    have e4 : ((c - 1) &&& 7).toNat = pc % 8 := by
      rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e1]
    have e5 : (if (c - 1) &&& 7 == 7 then leaderByte ir.leaders.bytes ((c - 1) >>> 3).toNat else w) =
        leaderByte ir.leaders.bytes (pc / 8) <<< (7 - pc % 8).toUInt8 := by
      split
      · rename_i g
        have g : pc % 8 = 7 := by rw [← e4, beq_iff_eq.mp g]; rfl
        rw [e3, g]; exact (UInt8.shiftLeft_zero).symm
      · rename_i g
        have g : pc % 8 ≠ 7 := fun x => g (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e4, x]; rfl)))
        rw [hw (by omega), show (pc + 1) / 8 = pc / 8 by omega, show 8 - (pc + 1) % 8 = 7 - pc % 8 by omega]
    have next : pc % 8 ≠ 0 → leaderByte ir.leaders.bytes (pc / 8) <<< (7 - pc % 8).toUInt8 <<< 1 =
        leaderByte ir.leaders.bytes (pc / 8) <<< (8 - pc % 8).toUInt8 := fun g => by
      have := shl_shl ⟨7 - pc % 8, by omega⟩ (leaderByte ir.leaders.bytes (pc / 8))
      rw [show 8 - pc % 8 = 7 - pc % 8 + 1 by omega]; exact this
    have e6 : (0x100000001 + (c - 1)).toNat = midBase + pc := by
      rw [UInt64.toNat_add, e1]; exact Nat.mod_eq_of_lt (by show 0x100000001 + pc < _; omega)
    have e7 : pc.toUInt32.toNat = pc := Nat.mod_eq_of_lt (by omega)
    have e8 : fill ir (pc + 1) t = if ir.isLeader pc then fill ir pc t
        else if (FastByteSlab.baReadU64LE ir.slots (16 * pc)).toUInt8 == 0 then fill ir pc t else fill ir pc (t.set! pc (midBase + pc)) := by
      have b1 := fillWords_eq ir (pc + 1) t (by omega) hs
      have p1 : pc.toUInt64.toNat = pc := Nat.mod_eq_of_lt (by omega)
      have p2 : (16 * pc.toUInt64).toNat = 16 * pc := by rw [UInt64.toNat_mul, p1]; exact Nat.mod_eq_of_lt (by show 16 * pc < _; omega)
      have p3 : (0x100000001 + pc.toUInt64).toNat = midBase + pc := by
        rw [UInt64.toNat_add, p1]; exact Nat.mod_eq_of_lt (by show 0x100000001 + pc < _; omega)
      rw [← b1, fillWords]
      change (if bitOf ir.leaders.bytes pc.toUInt64 then _ else _) = _
      rw [p2, p3, fillWords_eq ir pc _ (by omega) (by omega), fillWords_eq ir pc _ (by omega) (by omega), bitOf_eq, p1]
      rfl
    have e9 : ir.isLeader pc = (leaderByte ir.leaders.bytes (pc / 8) <<< (7 - pc % 8).toUInt8 &&& 128 != 0) := by
      have := top_bit ⟨pc % 8, by omega⟩ (leaderByte ir.leaders.bytes (pc / 8))
      exact (test_byte ir.leaders pc).trans this.symm
    rw [interior, e8, e9]
    dsimp only
    rw [e5, e2, e6, interior_eq ir pc _ _ _ e1 (by omega) (by omega) next, interior_eq ir pc _ _ _ e1 (by omega) (by omega) next]

def targets (ir : PackedIrProg) (hs : Array Header) : Array Nat :=
  let n := ir.numSlots
  if n ≤ 0x80000000 && 16 * n ≤ ir.slots.size then
    if n == 0 then #[] else interior ir.leaders.bytes ir.slots n n.toUInt64 (leaderByte ir.leaders.bytes (n / 8) <<< (8 - n % 8).toUInt8) (seed ir hs hs.size 0 (Array.replicate n 0))
  else table ir hs

theorem targets_eq (ir : PackedIrProg) (hs : Array Header) : targets ir hs = table ir hs := by
  unfold targets
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold table
    dsimp only
    split
    · rfl
    · exact interior_eq ir _ _ _ _ (Nat.mod_eq_of_lt (by omega)) h.1 h.2 fun _ => rfl
  · rfl

/-! ### What one look at the slots of a block leaves behind

Eight words for each block, by its number: where it starts and ends, `blockMaxCu`, flags, and the two halves of the meter's `scanU`: the units up to the first
slot that may fault, and the last operation. The last two words are free. The flags speak about slots that are not there: without 8 no 8-byte store to the frame,
without 16 no 8-byte load from it behind one, without 32 no tag from 24 on, and without 64 nothing that can start or end a slice, so the block is one plain
slice. -/

open SlotWord (off get put among)
open X64Emit.Meter (spanW minCuW faultsW scanOf)
open X64Emit.Meter.Table (single singleFaults scanU)

@[inline] def seen (lo : UInt64) (fl : UInt32) : UInt32 :=
  let tag := IrOpView.byte0 lo
  if tag < 21 then fl
  else if tag ≥ 24 then (if tag == 28 then fl ||| 32 else fl ||| 96)
  else if tag == 22 then (if IrOpView.byte1 lo ≥ 3 then fl ||| 8 else fl)
  else if tag == 21 then (if IrOpView.byte1 lo ≥ 3 && fl &&& 8 != 0 then fl ||| 16 else fl)
  else fl

/-- The flags of the operations from `pc` on. -/
def flagsOf (ir : PackedIrProg) (e : UInt32) : Nat → UInt32 → UInt32 → UInt32
  | 0, _, fl => fl
  | k + 1, pc, fl =>
    let lo := SlotWord.lo ir pc
    let next := pc + (spanW lo).toUInt32
    if next < e then flagsOf ir e k next (seen lo fl) else seen lo fl

@[inline] def close (out : ByteArray) (i s e units fl last sure : UInt32) : ByteArray :=
  put (put (put (put (put (put out (8 * i) s) (8 * i + 1) e) (8 * i + 2) units) (8 * i + 3) fl) (8 * i + 4) sure) (8 * i + 5) last

theorem word_ix {j w : UInt32} (hj : j.toNat < 2 ^ 23) (hw : w.toNat < 8) : (8 * j + w).toNat = 8 * j.toNat + w.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_mul, show (8 : UInt32).toNat = 8 from rfl]; omega

private theorem same_set {a b : ByteArray} {p : Nat} {x y : UInt8} (h : a = b) (e : x = y) :
    a.set! p x = b.set! p y := by rw [h, e]

set_option maxHeartbeats 600000 in
/-- Two adjacent words have exactly the representation read by the meter. -/
private theorem write_pair (b : ByteArray) (p : Nat) (x y : UInt32) (h : p + 8 ≤ b.size) :
    FastByteSlab.baWriteU64LE b p (IrOpView.packHi x y) =
      FastByteSlab.baWriteU32LE (FastByteSlab.baWriteU32LE b p x) (p + 4) y := by
  unfold FastByteSlab.baWriteU64LE
  rw [ite_eq_left h]
  have h' : p + 4 + 4 ≤ (FastByteSlab.baWriteU32LE b p x).size := by
    rw [FastByteSlab.baWriteU32LE_size]; omega
  rw [FastByteSlab.baWriteU32LE, ite_eq_left h', FastByteSlab.baWriteU32LE,
      ite_eq_left (by omega : p + 4 ≤ b.size)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  iterate 8 (apply same_set)
  · rfl
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [IrOpView.packHi, BitVec.getLsbD_of_ge]
  all_goals
    simp [show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
      show ¬ 32 + i < 32 by omega, show ¬ 40 + i < 32 by omega,
      show ¬ 48 + i < 32 by omega, show ¬ 56 + i < 32 by omega,
      show 40 + i - 32 = 8 + i by omega, show 48 + i - 32 = 16 + i by omega,
      show 56 + i - 32 = 24 + i by omega]

/-- Keep the original partial writes on truncated records and wrapped indices. -/
@[inline] private def closePacked (out : ByteArray) (i s e units fl last sure : UInt32) : ByteArray :=
  if i < 0x800000 && off 2 (8 * i + 6) ≤ out.size then
    let out := FastByteSlab.baWriteU64LE out (off 2 (8 * i)) (IrOpView.packHi s e)
    let out := FastByteSlab.baWriteU64LE out (off 2 (8 * i + 2)) (IrOpView.packHi units fl)
    FastByteSlab.baWriteU64LE out (off 2 (8 * i + 4)) (IrOpView.packHi sure last)
  else close out i s e units fl last sure

@[csimp] private theorem close_eq_packed : close = closePacked := by
  funext out i s e u f l r
  unfold closePacked
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i.toNat < 2 ^ 23 := UInt32.lt_iff_toNat_lt.mp h.1
    have ix (w : UInt32) (hw : w.toNat < 8) : off 2 (8 * i + w) = 32 * i.toNat + 4 * w.toNat := by
      rw [SlotWord.off_eq (by decide), word_ix hi hw, show 2 ^ (2 : UInt64).toNat = 4 from rfl]
      omega
    have ix0 := ix 0 (by decide)
    rw [UInt32.add_zero, show (0 : UInt32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at ix0
    have room := h.2
    rw [ix 6 (by decide), show (6 : UInt32).toNat = 6 from rfl] at room
    unfold close put
    simp only [ix0, ix 1 (by decide), ix 2 (by decide), ix 3 (by decide), ix 4 (by decide), ix 5 (by decide),
      show (1 : UInt32).toNat = 1 from rfl, show (2 : UInt32).toNat = 2 from rfl,
      show (3 : UInt32).toNat = 3 from rfl, show (4 : UInt32).toNat = 4 from rfl,
      show (5 : UInt32).toNat = 5 from rfl, Nat.reduceMul]
    rw [write_pair _ _ r _ (by simp only [FastByteSlab.baWriteU64LE_size]; omega),
        write_pair _ _ u _ (by simp only [FastByteSlab.baWriteU64LE_size]; omega),
        write_pair _ _ s _ (by omega)]
  · rfl

#trjitt_verify_axioms close_eq_packed

/-- Over the operations of block `i` from `pc` on. `cu` are the least units before it, `mx` the most. -/
def tally (ir : PackedIrProg) (i s e : UInt32) : Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ByteArray → ByteArray
  | 0, _, cu, mx, sure, fl, out => close out i s e mx fl 0xffffffff (if sure == 0 then cu else sure)
  | k + 1, pc, cu, mx, sure, fl, out =>
    let lo := SlotWord.lo ir pc
    if single lo then
      let sure := if sure == 0 && singleFaults lo then cu + 1 else sure
      if pc + 1 < e then tally ir i s e k (pc + 1) (cu + 1) (mx + 1) sure (seen lo fl) out
      else close out i s e (mx + 1) (seen lo fl) pc (if sure == 0 then cu + 1 else sure)
    else
      let sure := if sure == 0 && faultsW lo then cu + 1 else sure
      let cu := cu + (minCuW lo).toUInt32
      let mx := mx + (rawMaxCuOf lo).toUInt32
      let next := pc + (spanW lo).toUInt32
      if next < e then tally ir i s e k next cu mx sure (seen lo fl) out
      else close out i s e mx (seen lo fl) pc (if sure == 0 then cu else sure)

theorem stride_span (op : IrOpView) : op.slotStride = op.slotSpan := by cases op <;> rfl

theorem stride_word (lo : UInt64) : rawStrideOf lo = spanW lo := by
  rw [rawStrideOf_decodeSlot lo 0, X64Emit.Meter.spanW_eq lo 0, stride_span]

theorem single_max {lo : UInt64} (h : single lo = true) : rawMaxCuOf lo = 1 := by
  have key : ∀ t : UInt8, among 0x0ff7ffbe t = true → (t == 19) = false ∧ (t == 28) = false ∧ ¬ t ≥ 29 := SlotWord.tag_all (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := key _ h
  unfold rawMaxCuOf
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- One step for all operations. -/
theorem tally_step (ir : PackedIrProg) (i s e : UInt32) (k : Nat) (pc cu mx sure fl : UInt32) (out : ByteArray) :
    tally ir i s e (k + 1) pc cu mx sure fl out =
      let lo := SlotWord.lo ir pc
      let sure := if sure == 0 && faultsW lo then cu + 1 else sure
      let cu := cu + (minCuW lo).toUInt32
      let mx := mx + (rawMaxCuOf lo).toUInt32
      let next := pc + (spanW lo).toUInt32
      if next < e then tally ir i s e k next cu mx sure (seen lo fl) out
      else close out i s e mx (seen lo fl) pc (if sure == 0 then cu else sure) := by
  rw [tally]
  dsimp only
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := X64Emit.Meter.easy h
    rw [h1, h2, h3, single_max h]; rfl
  · rfl

theorem scan_step (ir : PackedIrProg) (e : UInt32) (k : Nat) (pc cu sure : UInt32) :
    scanU ir e (k + 1) pc cu sure =
      let lo := SlotWord.lo ir pc
      let sure := if sure == 0 && faultsW lo then cu + 1 else sure
      let cu := cu + (minCuW lo).toUInt32
      let next := pc + (spanW lo).toUInt32
      if next < e then scanU ir e k next cu sure else IrOpView.packHi pc (if sure == 0 then cu else sure) := by
  rw [scanU]
  dsimp only
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := X64Emit.Meter.easy h
    rw [h1, h2, h3]; rfl
  · rfl

/-- What the flags without 64 say about an operation: the scan for a plain slice goes past it. -/
theorem seen_plain (lo : UInt64) (fl : UInt32) (h : seen lo fl &&& 64 = 0) : fl &&& 64 = 0 ∧ (IrOpView.byte0 lo < 24 ∨ IrOpView.byte0 lo = 28) := by
  have or64 : ∀ x y : UInt32, (x ||| y) &&& 64 = 0 → x &&& 64 = 0 ∧ y &&& 64 = 0 := fun x y h => by
    have e : (x ||| y) &&& 64 = (x &&& 64) ||| (y &&& 64) := UInt32.toBitVec_inj.mp (by simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]; exact BitVec.and_or_distrib_right)
    rw [e] at h
    have hb := congrArg UInt32.toBitVec h
    rw [UInt32.toBitVec_or] at hb
    obtain ⟨a, b⟩ := BitVec.or_eq_zero_iff.mp hb
    exact ⟨UInt32.toBitVec_inj.mp a, UInt32.toBitVec_inj.mp b⟩
  unfold seen at h
  dsimp only at h
  split at h
  · rename_i g; exact ⟨h, Or.inl (UInt8.lt_iff_toNat_lt.mpr (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp g) (by decide)))⟩
  · split at h
    · split at h
      · rename_i g; exact ⟨(or64 _ _ h).1, Or.inr (beq_iff_eq.mp g)⟩
      · exact absurd (or64 _ _ h).2 (by decide)
    · rename_i g
      have g : IrOpView.byte0 lo < 24 := UInt8.not_le.mp g
      refine ⟨?_, Or.inl g⟩
      split at h
      · split at h
        · exact (or64 _ _ h).1
        · exact h
      · split at h
        · split at h
          · exact (or64 _ _ h).1
          · exact h
        · exact h

theorem flags_mono (ir : PackedIrProg) (e : UInt32) : ∀ k pc fl, flagsOf ir e k pc fl &&& 64 = 0 → fl &&& 64 = 0
  | 0, _, _, h => h
  | k + 1, pc, fl, h => by
    rw [flagsOf] at h
    dsimp only at h
    split at h
    · exact (seen_plain _ _ (flags_mono ir e k _ _ h)).1
    · exact (seen_plain _ _ h).1

theorem plain_tag {t : UInt8} (h : t < 24 ∨ t = 28) : (t == 24) = false ∧ (t == 25) = false ∧ (t == 26) = false ∧ (t == 27) = false ∧ ¬ t ≥ 29 := by
  have key : ∀ t : UInt8, (t < 24 ∨ t = 28) → (t == 24) = false ∧ (t == 25) = false ∧ (t == 26) = false ∧ (t == 27) = false ∧ ¬ t ≥ 29 :=
    SlotWord.tag_all (by decide +kernel)
  exact key t h

/-- **What `tally` writes**: the units, the flags, and the meter's scan. -/
theorem tally_eq (ir : PackedIrProg) (hz : ir.slots.size % 16 = 0) (i s e : UInt32) (he : e.toNat < 2 ^ 23) : ∀ (k : Nat) (pc cu mx sure fl : UInt32) (out : ByteArray),
    pc < e → e.toNat - pc.toNat ≤ k → tally ir i s e k pc cu mx sure fl out =
      close out i s e (mx + (blockCuSum ir pc.toNat e.toNat).toUInt32) (flagsOf ir e k pc fl)
        (IrOpView.word0 (scanU ir e k pc cu sure)) (IrOpView.word1 (scanU ir e k pc cu sure))
  | 0, pc, _, _, _, _, _, hp, hk => by have := UInt32.lt_iff_toNat_lt.mp hp; omega
  | k + 1, pc, cu, mx, sure, fl, out, hp, hk => by
    have hp' := UInt32.lt_iff_toNat_lt.mp hp
    have hsp := X64Emit.Meter.spanW_le (SlotWord.lo ir pc)
    have hlo : SlotWord.lo ir pc = rawLoAt ir pc.toNat := X64Emit.Meter.lo_at hz pc
    have epc : (pc + (spanW (SlotWord.lo ir pc)).toUInt32).toNat = pc.toNat + spanW (SlotWord.lo ir pc) := by
      rw [UInt32.toNat_add, show (spanW (SlotWord.lo ir pc)).toUInt32.toNat = spanW (SlotWord.lo ir pc) from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum : blockCuSum ir pc.toNat e.toNat = rawMaxCuOf (SlotWord.lo ir pc) + blockCuSum ir (pc.toNat + spanW (SlotWord.lo ir pc)) e.toNat := by
      rw [blockCuSum_of_lt ir hp', ← rawMaxCuOf_rawLoAt, ← rawStrideOf_rawLoAt, ← hlo, stride_word]
    have hpos : 0 < spanW (SlotWord.lo ir pc) := by
      rw [← stride_word, hlo, rawStrideOf_rawLoAt]; exact (ir.getSlot pc.toNat).slotStride_pos
    rw [tally_step, scan_step, flagsOf, hsum, toUInt32_add, ← u32_add_assoc]
    dsimp only
    split
    · rename_i h
      rw [tally_eq ir hz i s e he k _ _ _ _ _ _ h (by rw [epc]; omega), epc]
    · rename_i h
      have h' : ¬ pc.toNat + spanW (SlotWord.lo ir pc) < e.toNat := fun x => h (UInt32.lt_iff_toNat_lt.mpr (by rw [epc]; exact x))
      rw [blockCuSum_of_ge ir (by omega), u32_add_zero, IrOpView.word0_packHi, IrOpView.word1_packHi]

/-- Without flag 64 the scan for a plain slice arrives at the end. -/
theorem plain_scan (ir : PackedIrProg) (hz : ir.slots.size % 16 = 0) (e : UInt32) (he : e.toNat < 2 ^ 23) : ∀ (k f : Nat) (pc c fl : UInt32),
    pc < e → e.toNat - pc.toNat ≤ k → e.toNat - pc.toNat ≤ f → flagsOf ir e k pc fl &&& 64 = 0 →
    buildPlainSliceLoop ir e.toNat e f pc.toNat c = (e.toUInt64 <<< 32) ||| (c + (blockCuSum ir pc.toNat e.toNat).toUInt32).toUInt64
  | 0, _, pc, _, _, hp, hk, _, _ => by have := UInt32.lt_iff_toNat_lt.mp hp; omega
  | _ + 1, 0, pc, _, _, hp, _, hf, _ => by have := UInt32.lt_iff_toNat_lt.mp hp; omega
  | k + 1, f + 1, pc, c, fl, hp, hk, hf, h => by
    have hp' := UInt32.lt_iff_toNat_lt.mp hp
    have hsp := X64Emit.Meter.spanW_le (SlotWord.lo ir pc)
    have hlo : SlotWord.lo ir pc = rawLoAt ir pc.toNat := X64Emit.Meter.lo_at hz pc
    have epc : (pc + (spanW (SlotWord.lo ir pc)).toUInt32).toNat = pc.toNat + spanW (SlotWord.lo ir pc) := by
      rw [UInt32.toNat_add, show (spanW (SlotWord.lo ir pc)).toUInt32.toNat = spanW (SlotWord.lo ir pc) from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hpos : 0 < spanW (SlotWord.lo ir pc) := by
      rw [← stride_word, hlo, rawStrideOf_rawLoAt]; exact (ir.getSlot pc.toNat).slotStride_pos
    have hsum : blockCuSum ir pc.toNat e.toNat = rawMaxCuOf (SlotWord.lo ir pc) + blockCuSum ir (pc.toNat + spanW (SlotWord.lo ir pc)) e.toNat := by
      rw [blockCuSum_of_lt ir hp', ← rawMaxCuOf_rawLoAt, ← rawStrideOf_rawLoAt, ← hlo, stride_word]
    rw [flagsOf] at h
    dsimp only at h
    have hs : seen (SlotWord.lo ir pc) fl &&& 64 = 0 := by
      split at h
      · exact flags_mono ir e k _ _ h
      · exact h
    obtain ⟨t1, t2, t3, t4, t5⟩ := plain_tag (seen_plain _ _ hs).2
    rw [buildPlainSliceLoop, ite_eq_left hp', ← hlo]
    simp only [t1, t2, t3, t4, t5, fastWinInfoRawCPS, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hsum, toUInt32_add, ← u32_add_assoc, stride_word]
    by_cases g : pc + (spanW (SlotWord.lo ir pc)).toUInt32 < e
    · rw [ite_eq_left g] at h
      rw [← epc]
      exact plain_scan ir hz e he k f _ _ _ g (by rw [epc]; omega) (by rw [epc]; omega) h
    · have g' : ¬ pc.toNat + spanW (SlotWord.lo ir pc) < e.toNat := fun x => g (UInt32.lt_iff_toNat_lt.mpr (by rw [epc]; exact x))
      rw [blockCuSum_of_ge ir (by omega), u32_add_zero]
      cases f with
      | zero => rw [buildPlainSliceLoop]; simp only [g', ↓reduceIte]
      | succ f => rw [buildPlainSliceLoop, ite_eq_right g']

#trjitt_verify_axioms tally_eq
#trjitt_verify_axioms plain_scan

/-- A block without flag 64 is one plain slice. -/
theorem recover_plain (ir : PackedIrProg) (hz : ir.slots.size % 16 = 0) (bid s e u : UInt32) (he : e.toNat < 2 ^ 23) (lt : s < e) {k : Nat} (hk : e.toNat - s.toNat ≤ k)
    (h : flagsOf ir e k s 0 &&& 64 = 0) : recover ir ⟨bid, s, e, u⟩ = ⟨bid, s, e, u, 0x07ff, 0x07ff, #[]⟩ := by
  have lt' := UInt32.lt_iff_toNat_lt.mp lt
  obtain ⟨n, hn⟩ : ∃ n, e.toNat - s.toNat = n + 1 := ⟨e.toNat - s.toNat - 1, by omega⟩
  have hlo : SlotWord.lo ir s = rawLoAt ir s.toNat := X64Emit.Meter.lo_at hz s
  have ht : IrOpView.byte0 (rawLoAt ir s.toNat) < 24 ∨ IrOpView.byte0 (rawLoAt ir s.toNat) = 28 := by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [flagsOf] at h
    dsimp only at h
    rw [← hlo]
    split at h
    · exact (seen_plain _ _ (flags_mono ir e k _ _ h)).2
    · exact (seen_plain _ _ h).2
  obtain ⟨t1, t2, t3, t4, t5⟩ := plain_tag ht
  have hp := plain_scan ir hz e he k (e.toNat - s.toNat) s 0 0 lt hk (Nat.le_refl _) h
  rw [hn, buildPlainSliceLoop, ite_eq_left lt'] at hp
  simp only [t1, t2, t3, t4, t5, fastWinInfoRawCPS, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, UInt32.zero_add] at hp
  have hpos : 0 < rawStrideOf (rawLoAt ir s.toNat) := by rw [rawStrideOf_rawLoAt]; exact (ir.getSlot s.toNat).slotStride_pos
  -- more fuel changes nothing: the scan stands at the end
  have hp' : buildPlainSliceLoop ir e.toNat e (e.toNat - (s.toNat + rawStrideOf (rawLoAt ir s.toNat))) (s.toNat + rawStrideOf (rawLoAt ir s.toNat))
      (rawMaxCuOf (rawLoAt ir s.toNat)).toUInt32 = (e.toUInt64 <<< 32) ||| ((blockCuSum ir s.toNat e.toNat).toUInt32).toUInt64 := by
    have hsp := X64Emit.Meter.spanW_le (SlotWord.lo ir s)
    have epc : (s + (spanW (SlotWord.lo ir s)).toUInt32).toNat = s.toNat + spanW (SlotWord.lo ir s) := by
      rw [UInt32.toNat_add, show (spanW (SlotWord.lo ir s)).toUInt32.toNat = spanW (SlotWord.lo ir s) from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum : blockCuSum ir s.toNat e.toNat = rawMaxCuOf (rawLoAt ir s.toNat) + blockCuSum ir (s.toNat + rawStrideOf (rawLoAt ir s.toNat)) e.toNat := by
      rw [blockCuSum_of_lt ir lt', ← rawMaxCuOf_rawLoAt, ← rawStrideOf_rawLoAt]
    rw [stride_word, ← hlo] at hpos hsum ⊢
    rw [hsum]
    by_cases g : s + (spanW (SlotWord.lo ir s)).toUInt32 < e
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [flagsOf] at h
      dsimp only at h
      rw [ite_eq_left g] at h
      have := plain_scan ir hz e he k (e.toNat - (s.toNat + spanW (SlotWord.lo ir s))) _ (rawMaxCuOf (SlotWord.lo ir s)).toUInt32 _ g (by rw [epc]; omega) (by rw [epc]; omega) h
      rw [epc] at this
      rw [this, toUInt32_add]
    · have g' : ¬ s.toNat + spanW (SlotWord.lo ir s) < e.toNat := fun x => g (UInt32.lt_iff_toNat_lt.mpr (by rw [epc]; exact x))
      rw [blockCuSum_of_ge ir (by omega), show e.toNat - (s.toNat + spanW (SlotWord.lo ir s)) = 0 by omega, buildPlainSliceLoop, Nat.add_zero]
      simp only [g', ↓reduceIte]
  unfold recover
  dsimp only
  rw [hn, buildSlicesOuterLoop]
  simp only [lt', ↓reduceIte, pubkeySliceRaw?, fastWinInfoRawCPS, t1, t2, t3, t4, t5, decide_false, Bool.false_and, Bool.false_eq_true, Bool.false_or, hp',
    unpack_hi, unpack_lo, done_slices, UInt32.ofNat_toNat, Array.map_push, Array.map_empty]
  simp [compactSlices, localSlice] <;> rfl

@[inline] def word (out : ByteArray) (i : UInt32) (w : UInt32) : UInt32 := get out (8 * i + w)

/-- `walk` with the records. -/
def survey (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    Nat → Nat → Array Header → Array Header → Array MachBlock → ByteArray → ((Array Header × Array Header) × Array MachBlock) × ByteArray
  | 0, _, hs, os, bs, out => (((hs, os), bs), out)
  | n + 1, i, hs, os, bs, out =>
    if i < cfg.blockStart.size && i < cfg.blockEnd.size then
      let s := cfg.blockStart[i]!
      let e := cfg.blockEnd[i]!
      if s < e && e.toNat ≤ ir.numSlots && ir.isLeader s.toNat && Reach.keep live s.toNat then
        let j := hs.size.toUInt32
        let out := tally ir j s e (e.toNat - s.toNat + 1) s 0 0 0 0 out
        let units := word out j 2
        let b : MachBlock := if word out j 3 &&& 64 == 0 then ⟨j, s, e, units, 0x07ff, 0x07ff, #[]⟩ else cut ir j s e
        let h : Header := ⟨j, s, e, units⟩
        survey ir cfg live n (i + 1) (hs.push h) (os.push h) (bs.push b) out
      else survey ir cfg live n (i + 1) hs os bs out
    else (((hs, os), bs), out)

/-- With equal seeds the two header arrays get the same pushes, even when some
    blocks are skipped. The end column can be a shifted view of the starts. -/
private def surveyRows (ir : PackedIrProg) (a b : Array UInt32) (shift : Nat) (live : Option BitSet) :
    Nat → Nat → Array Header → Array MachBlock → ByteArray → ((Array Header × Array Header) × Array MachBlock) × ByteArray
  | 0, _, hs, bs, out => (((hs, hs), bs), out)
  | n + 1, i, hs, bs, out =>
    if i < a.size && i + shift < b.size then
      let s := a[i]!
      let e := b[i + shift]!
      if s < e && e.toNat ≤ ir.numSlots && bitOf ir.leaders.bytes s.toUInt64 && Reach.keep live s.toNat then
        let j := hs.size.toUInt32
        let out := tally ir j s e (e.toNat - s.toNat + 1) s 0 0 0 0 out
        let units := word out j 2
        let block : MachBlock := if word out j 3 &&& 64 == 0 then ⟨j, s, e, units, 0x07ff, 0x07ff, #[]⟩ else cut ir j s e
        let h : Header := ⟨j, s, e, units⟩
        surveyRows ir a b shift live n (i + 1) (hs.push h) (bs.push block) out
      else surveyRows ir a b shift live n (i + 1) hs bs out
    else (((hs, hs), bs), out)

private theorem surveyRows_eq (ir : PackedIrProg) (cfg : CfgSummary) (a b : Array UInt32)
    (shift : Nat) (live : Option BitSet)
    (hb : ∀ j, (decide (j < a.size) && decide (j + shift < b.size)) =
      (decide (j < cfg.blockStart.size) && decide (j < cfg.blockEnd.size)))
    (vals : ∀ j, j < cfg.blockStart.size → j < cfg.blockEnd.size →
      a[j]! = cfg.blockStart[j]! ∧ b[j + shift]! = cfg.blockEnd[j]!) :
    ∀ n i hs bs out, surveyRows ir a b shift live n i hs bs out = survey ir cfg live n i hs hs bs out
  | 0, _, _, _, _ => rfl
  | n + 1, i, hs, bs, out => by
    rw [surveyRows, survey, hb]
    split
    · rename_i inside
      simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
      obtain ⟨s, e⟩ := vals i inside.1 inside.2
      dsimp only
      rw [s, e, bitOf_eq, UInt32.toNat_toUInt64]
      change (if _ && ir.isLeader _ && _ then _ else _) = _
      split <;> exact surveyRows_eq ir cfg a b shift live hb vals n _ _ _ _
    · rfl

@[inline] private def surveyOne (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :=
  surveyRows ir cfg.blockStart cfg.blockEnd 0 live

private theorem surveyOne_eq (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ n i hs bs out, surveyOne ir cfg live n i hs bs out = survey ir cfg live n i hs hs bs out :=
  surveyRows_eq ir cfg _ _ 0 live (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)

#trjitt_verify_axioms surveyOne_eq

/-- Record `j` is about the block of header `h`. -/
structure Rec (ir : PackedIrProg) (out : ByteArray) (j : Nat) (h : Header) : Prop where
  start : word out j.toUInt32 0 = h.startPc
  stop  : word out j.toUInt32 1 = h.endPc
  units : word out j.toUInt32 2 = h.blockMaxCu
  flags : word out j.toUInt32 3 = flagsOf ir h.endPc (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0
  sure  : word out j.toUInt32 4 = IrOpView.word1 (scanU ir h.endPc (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0 0)
  last  : word out j.toUInt32 5 = IrOpView.word0 (scanU ir h.endPc (h.endPc.toNat - h.startPc.toNat + 1) h.startPc 0 0)

/-- Every header has its record. -/
def Recs (ir : PackedIrProg) (hs : Array Header) (out : ByteArray) : Prop := ∀ j (h : j < hs.size), Rec ir out j hs[j]

theorem close_size (out : ByteArray) (i s e u f l r : UInt32) : (close out i s e u f l r).size = out.size := by
  unfold close; simp only [X64Emit.Meter.put_size]

theorem close_self {out : ByteArray} {i : UInt32} (hi : i.toNat < 2 ^ 23) (hs : 32 * i.toNat + 32 ≤ out.size) (s e u f l r : UInt32) :
    word (close out i s e u f l r) i 0 = s ∧ word (close out i s e u f l r) i 1 = e ∧ word (close out i s e u f l r) i 2 = u ∧
    word (close out i s e u f l r) i 3 = f ∧ word (close out i s e u f l r) i 4 = r ∧ word (close out i s e u f l r) i 5 = l := by
  have ix := fun (w : UInt32) (hw : w.toNat < 8) => word_ix hi hw
  have ne : ∀ {a b : UInt32}, a.toNat < 8 → b.toNat < 8 → a.toNat ≠ b.toNat → 8 * i + a ≠ 8 * i + b := fun ha hb hab h => by
    have := congrArg UInt32.toNat h; rw [ix _ ha, ix _ hb] at this; omega
  have ne0 : ∀ {b : UInt32}, b.toNat < 8 → 0 ≠ b.toNat → 8 * i ≠ 8 * i + b := fun hb hab h => by
    have := congrArg UInt32.toNat h; rw [ix _ hb, UInt32.toNat_mul, show (8 : UInt32).toNat = 8 from rfl] at this; omega
  have e0 : 8 * i + 0 = 8 * i := UInt32.add_zero _
  have b0 : 4 * (8 * i).toNat + 4 ≤ out.size := by rw [← e0, ix 0 (by decide)]; show 4 * (8 * _ + 0) + 4 ≤ _; omega
  have bd : ∀ w : UInt32, w.toNat < 8 → 4 * (8 * i + w).toNat + 4 ≤ out.size := fun w hw => by rw [ix w hw]; omega
  unfold word close
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]
    repeat rw [X64Emit.Meter.get_put_ne (Ne.symm (ne0 (by decide) (by decide)))]
    exact X64Emit.Meter.get_put_self b0 _
  all_goals
    repeat rw [X64Emit.Meter.get_put_ne (ne (by decide) (by decide) (by decide))]
    exact X64Emit.Meter.get_put_self (by simp only [X64Emit.Meter.put_size]; exact bd _ (by decide)) _

theorem close_ne {out : ByteArray} {i j w : UInt32} (hi : i.toNat < 2 ^ 23) (hj : j.toNat < 2 ^ 23) (hw : w.toNat < 8) (h : i.toNat ≠ j.toNat) (s e u f l r : UInt32) :
    word (close out i s e u f l r) j w = word out j w := by
  have ne : ∀ {a : UInt32}, a.toNat < 8 → 8 * i + a ≠ 8 * j + w := fun ha g => by
    have := congrArg UInt32.toNat g; rw [word_ix hi ha, word_ix hj hw] at this; omega
  have ne0 : 8 * i ≠ 8 * j + w := by have := ne (a := 0) (by decide); rwa [UInt32.add_zero] at this
  unfold word close
  repeat rw [X64Emit.Meter.get_put_ne (ne (by decide))]
  exact X64Emit.Meter.get_put_ne ne0 _

theorem survey_eq (ir : PackedIrProg) (hz : ir.slots.size % 16 = 0) (hN : ir.numSlots < 2 ^ 23) (cfg : CfgSummary) (live : Option BitSet) : ∀ n i hs os (out : ByteArray),
    hs.size + n < 2 ^ 23 → 32 * (hs.size + n) ≤ out.size → Recs ir hs out →
    (survey ir cfg live n i hs os (hs.map (recover ir)) out).1 = (collect ir cfg live n i hs os, (collect ir cfg live n i hs os).1.map (recover ir)) ∧
      Recs ir (collect ir cfg live n i hs os).1 (survey ir cfg live n i hs os (hs.map (recover ir)) out).2 ∧
      32 * (collect ir cfg live n i hs os).1.size ≤ (survey ir cfg live n i hs os (hs.map (recover ir)) out).2.size
  | 0, _, _, _, _, _, h2, hr => ⟨rfl, hr, h2⟩
  | n + 1, i, hs, os, out, h1, h2, hr => by
    rw [survey, collect]
    split
    · dsimp only
      have el : decide (cfg.blockStart[i]! < cfg.blockEnd[i]!) = decide (cfg.blockStart[i]!.toNat < cfg.blockEnd[i]!.toNat) :=
        decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
      rw [el]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have lt := h.1.1.1
        have he := h.1.1.2
        generalize cfg.blockStart[i]! = s at lt he ⊢
        generalize cfg.blockEnd[i]! = e at lt he ⊢
        have lt' : s < e := UInt32.lt_iff_toNat_lt.mpr lt
        have ej : hs.size.toUInt32.toNat = hs.size := Nat.mod_eq_of_lt (by omega)
        have hj : hs.size.toUInt32.toNat < 2 ^ 23 := by omega
        rw [tally_eq ir hz _ s e (by omega) _ _ _ _ _ _ _ lt' (by omega), UInt32.zero_add, ← units]
        obtain ⟨w0, w1, w2, w3, w4, w5⟩ := close_self (out := out) hj (by omega) s e
          (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32 (flagsOf ir e (e.toNat - s.toNat + 1) s 0)
          (IrOpView.word0 (scanU ir e (e.toNat - s.toNat + 1) s 0 0)) (IrOpView.word1 (scanU ir e (e.toNat - s.toNat + 1) s 0 0))
        rw [w2, w3, ite_eq_left (units_pos ir _ _ lt)]
        have hb : (if flagsOf ir e (e.toNat - s.toNat + 1) s 0 &&& 64 == 0 then
              (⟨hs.size.toUInt32, s, e, (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32, 0x07ff, 0x07ff, #[]⟩ : MachBlock)
            else cut ir hs.size.toUInt32 s e) = recover ir ⟨hs.size.toUInt32, s, e, (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32⟩ := by
          split
          · rename_i g
            exact (recover_plain ir hz _ s e _ (by omega) lt' (by omega) (beq_iff_eq.mp g)).symm
          · exact cut_eq ir cfg _ s e lt
        rw [hb, ← Array.map_push]
        refine survey_eq ir hz hN cfg live n (i + 1) _ _ _ (by rw [Array.size_push]; omega) (by rw [Array.size_push, close_size]; omega) ?_
        intro j hjs
        rw [Array.size_push] at hjs
        by_cases g : j = hs.size
        · subst g
          rw [Array.getElem_push_eq]
          exact ⟨w0, w1, w2, w3, w4, w5⟩
        · have hjl : j < hs.size := by omega
          have ejj : j.toUInt32.toNat = j := Nat.mod_eq_of_lt (by omega)
          rw [Array.getElem_push_lt hjl]
          have R := hr j hjl
          have k := fun (w : UInt32) (hw : w.toNat < 8) => close_ne (out := out) (i := hs.size.toUInt32) (j := j.toUInt32) (w := w) hj (by omega) hw (by omega) s e
            (sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0).toUInt32 (flagsOf ir e (e.toNat - s.toNat + 1) s 0)
            (IrOpView.word0 (scanU ir e (e.toNat - s.toNat + 1) s 0 0)) (IrOpView.word1 (scanU ir e (e.toNat - s.toNat + 1) s 0 0))
          exact ⟨(k 0 (by decide)).trans R.start, (k 1 (by decide)).trans R.stop, (k 2 (by decide)).trans R.units, (k 3 (by decide)).trans R.flags,
            (k 4 (by decide)).trans R.sure, (k 5 (by decide)).trans R.last⟩
      · exact survey_eq ir hz hN cfg live n (i + 1) hs os out (by omega) (by omega) hr
    · exact ⟨rfl, hr, by dsimp only; omega⟩

@[inline] def inputOf (ir : PackedIrProg) (cfg : CfgSummary) (r : (Array Header × Array Header) × Array MachBlock) : Input :=
  let ((hs, os), bs) := r
  let info : MachPlan := {
    version := ir.version, cfg := ir.cfg, entryPc := ir.entryPc.toUInt32, entryBlockId := 0,
    numSlots := ir.numSlots.toUInt32, hasInternalCalls := cfg.hasInternalCalls,
    hasSyscalls := cfg.hasSyscalls, hasCallReg := cfg.hasCallReg,
    blocks := #[], coldOocDescs := os, faultDescs := #[],
    callxTable := #[] }
  ⟨info, hs, (if cfg.hasCallReg then targets ir hs else #[]), fun i => bs[i]?.getD default⟩

/-- `inputOf` without the table of indirect calls: what the plan says of the whole program, the headers and the blocks. -/
@[inline] def partsOf (ir : PackedIrProg) (cfg : CfgSummary) (r : (Array Header × Array Header) × Array MachBlock) : MachPlan × Array Header × (Nat → MachBlock) :=
  let ((hs, os), bs) := r
  ({ version := ir.version, cfg := ir.cfg, entryPc := ir.entryPc.toUInt32, entryBlockId := 0,
     numSlots := ir.numSlots.toUInt32, hasInternalCalls := cfg.hasInternalCalls,
     hasSyscalls := cfg.hasSyscalls, hasCallReg := cfg.hasCallReg,
     blocks := #[], coldOocDescs := os, faultDescs := #[],
     callxTable := #[] }, hs, fun i => bs[i]?.getD default)

/-- Allocate at most one header and one block slot per candidate. In physical
    order the sentinel closes the last block, even when there are no leaders. -/
private def records (hot : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :=
  if hot.slots.size % 16 == 0 && hot.numSlots < 0x800000 && cfg.rpoOrder.isEmpty then
    let a := edges hot.leaders.bytes hot.numSlots 0 0 #[]
    let n := a.size
    let v := a.push hot.numSlots.toUInt32
    surveyRows hot v v 1 live n 0 (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
      (ElfReloc.zeroByteArray (32 * n))
  else
    let c := bounds hot cfg
    let n := min c.blockStart.size c.blockEnd.size
    if hot.slots.size % 16 == 0 && hot.numSlots < 0x800000 && n < 0x800000 then
      surveyOne hot c live n 0 (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
        (ElfReloc.zeroByteArray (32 * n))
    else (walk hot c live n 0 #[] #[] #[], .empty)

private theorem records_eq (hot : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    records hot cfg live =
      let c := bounds hot cfg
      let n := min c.blockStart.size c.blockEnd.size
      if hot.slots.size % 16 == 0 && hot.numSlots < 0x800000 && n < 0x800000 then
        surveyOne hot c live n 0 #[] #[] (ElfReloc.zeroByteArray (32 * n))
      else (walk hot c live n 0 #[] #[] #[], .empty) := by
  unfold records
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have small : hot.numSlots < 0x80000000 := by omega
    have pair := edges_eq hot.leaders.bytes hot.numSlots.toUInt32 hot.numSlots 0 0 #[] #[]
      ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    dsimp only at pair
    obtain ⟨eq, adj, le⟩ := pair
    simp only [bounds, BlockOrder.arrange, small, h.2, ↓reduceIte, eq]
    generalize scan hot.leaders.bytes hot.numSlots.toUInt32 hot.numSlots 0 0 #[] #[] = r at adj le ⊢
    obtain ⟨a, b⟩ := r
    dsimp only at adj le ⊢
    rw [adj.1, Nat.min_self]
    have hn : a.size < 0x800000 := by simp only [Array.size_empty, Nat.zero_add] at le; omega
    simp only [h.1.1, h.1.2, hn, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, surveyOne_eq]
    apply surveyRows_eq
    · intro j
      simp only [Array.size_push, adj.1]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · intro j hj _
      dsimp only at hj ⊢
      refine ⟨?_, (adj.2 j hj).symm⟩
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt hj, getElem!_pos a j hj]
  · rfl

#trjitt_verify_axioms records_eq

/-- `X64Stream.build` with its blocks made, and the records of its headers; no record where the program is too large for them. -/
def buildRecs (ir : PackedIrProg) (cfg : CfgSummary) : Input × ByteArray :=
  let hot := Reach.directView ir
  let (r, recs) := records hot cfg (ReachWords.mask ir cfg)
  (inputOf ir cfg r, recs)

theorem buildRecs_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    (buildRecs ir cfg).1 = build ir cfg ∧ ((buildRecs ir cfg).2.size ≠ 0 →
      Recs (Reach.directView ir) (build ir cfg).headers (buildRecs ir cfg).2 ∧ 32 * (build ir cfg).headers.size ≤ (buildRecs ir cfg).2.size) := by
  have key : ∀ r : Array Header × Array Header,
      r = collect (Reach.directView ir) (directBounds (Reach.directView ir) cfg) (Reach.mask ir cfg)
        (min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size) 0 #[] #[] →
      inputOf ir cfg (r, r.1.map (recover (Reach.directView ir))) = build ir cfg := fun r h => by
    subst h
    unfold inputOf build
    dsimp only
    simp only [targets_eq, Array.getElem?_map]
  unfold buildRecs
  dsimp only
  rw [records_eq]
  dsimp only
  rw [bounds_eq, ReachWords.mask_eq, surveyOne_eq]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := survey_eq (Reach.directView ir) h.1.1 h.1.2 (directBounds (Reach.directView ir) cfg) (Reach.mask ir cfg)
      (min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size) 0 #[] #[]
      (ElfReloc.zeroByteArray (32 * min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size))
      (by simpa using h.2) (by simp) (fun j hj => absurd hj (Nat.not_lt_zero _))
    rw [Array.map_empty] at this
    exact ⟨(congrArg (inputOf ir cfg) this.1).trans (key _ rfl), fun _ => this.2⟩
  · have := walk_eq (Reach.directView ir) (directBounds (Reach.directView ir) cfg) (Reach.mask ir cfg)
      (min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size) 0 #[] #[]
    rw [Array.map_empty] at this
    exact ⟨(congrArg (inputOf ir cfg) this).trans (key _ rfl), fun h => absurd rfl h⟩

/-- `buildRecs` without the table. -/
def buildParts (ir : PackedIrProg) (cfg : CfgSummary) : (MachPlan × Array Header × (Nat → MachBlock)) × ByteArray :=
  let hot := Reach.directView ir
  let (r, recs) := records hot cfg (ReachWords.mask ir cfg)
  (partsOf ir cfg r, recs)

theorem buildParts_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    buildParts ir cfg = (((buildRecs ir cfg).1.info, (buildRecs ir cfg).1.headers, (buildRecs ir cfg).1.block), (buildRecs ir cfg).2) := rfl

theorem build_targets (ir : PackedIrProg) (cfg : CfgSummary) : (build ir cfg).targets = if cfg.hasCallReg then table ir (build ir cfg).headers else #[] := rfl

/-- The input alone. -/
@[inline] def buildStored (ir : PackedIrProg) (cfg : CfgSummary) : Input := (buildRecs ir cfg).1

theorem buildStored_eq (ir : PackedIrProg) (cfg : CfgSummary) : buildStored ir cfg = build ir cfg := (buildRecs_eq ir cfg).1

#trjitt_verify_axioms cut_eq
#trjitt_verify_axioms scan_eq
#trjitt_verify_axioms targets_eq
#trjitt_verify_axioms buildRecs_eq
#trjitt_verify_axioms buildStored_eq

end Trjitt.Backend.X64StreamWalk
