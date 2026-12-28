import Trjitt.AxiomGate
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.OpMeta

/-! Direct control flow for machine planning. See ReachProofs for semantic closure. -/

namespace Trjitt.Backend.Reach

open Trjitt.Sbpf Trjitt.Ir

/-- Overapproximate returns by taking both edges at each direct call. The
    continuation remains live even when the callee happens never to return. -/
def successors (pc : Nat) : IrOpView → List Nat
  | .empty | .exit | .callReg _ => []
  | .callImm tgt => [tgt.toNat, pc + 1]
  | .ja off => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    [jumpTargetPc pc off, pc + 1]
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => [jumpTargetPc (pc + 1) off, pc + 2]
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    [((pc : Int) + (stride : Int) + off.toInt).toNat, pc + stride]
  | op => [pc + op.slotStride]

/-- The block starts a control transfer at `pc` creates. A direct call to an empty slot is a trap, so its
    target is none: it can be the second slot of an `lddw`, where a cut would lose the way behind it. -/
def starts (p : PackedIrProg) (pc : Nat) : IrOpView → List Nat
  | .callImm tgt => if p.getSlot tgt.toNat == .empty then [pc + 1] else [tgt.toNat, pc + 1]
  | op => successors pc op

/-- Rebuild direct destinations from executable heads only. A branch retained
    in a macro tail describes its raw replay, not a new native boundary. -/
def markDirect (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | n+1, pc, bs =>
    if pc ≥ p.numSlots then bs else
    let op := p.getSlot pc
    let next := pc + op.slotStride
    let bs := if op.isBlockTerminator then
      (starts p pc op).foldl BitSet.set (bs.set next)
    else bs
    markDirect p n next bs

/-- Whether slot `pc` is empty, from its raw tag. -/
@[inline] def emptySlotFast (p : PackedIrProg) (pc : Nat) : Bool :=
  if 16 * pc + 16 ≤ p.slots.size then IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) == 0 else true

/-- Zero-allocation raw-tag fast path for `markDirect` (`0` `IrOpView` boxes, `0` `List Nat`). -/
def markDirectFast (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | n + 1, pc, bs =>
    if pc ≥ p.numSlots then bs
    else
      let base := 16 * pc
      if base + 16 ≤ p.slots.size then
        let lo := FastByteSlab.baReadU64LE p.slots base
        match IrOpView.byte0 lo with
        | 0  => markDirectFast p n (pc + 1) bs
        | 1  => markDirectFast p n (pc + 1) bs
        | 2  => markDirectFast p n (pc + 1) bs
        | 3  => markDirectFast p n (pc + 1) bs
        | 4  => markDirectFast p n (pc + 1) bs
        | 5  => markDirectFast p n (pc + 1) bs
        | 6  => markDirectFast p n (pc + 2) bs
        | 7  => markDirectFast p n (pc + 1) bs
        | 8  => markDirectFast p n (pc + 1) bs
        | 9  => markDirectFast p n (pc + 1) bs
        | 10 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markDirectFast p n next ((bs.set next).set (jumpTargetPc pc off))
        | 11 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markDirectFast p n next (((bs.set next).set (jumpTargetPc pc off)).set (pc + 1))
        | 12 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markDirectFast p n next (((bs.set next).set (jumpTargetPc pc off)).set (pc + 1))
        | 13 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markDirectFast p n next (((bs.set next).set (jumpTargetPc pc off)).set (pc + 1))
        | 14 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markDirectFast p n next (((bs.set next).set (jumpTargetPc pc off)).set (pc + 1))
        | 15 =>
          let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
          let tgt := (IrOpView.word0 hi).toNat
          let next := pc + 1
          let bs := bs.set next
          markDirectFast p n next ((if emptySlotFast p tgt then bs else bs.set tgt).set (pc + 1))
        | 16 =>
          let next := pc + 1
          markDirectFast p n next ((bs.set next).set (pc + 1))
        | 17 =>
          let next := pc + 1
          markDirectFast p n next (bs.set next)
        | 18 =>
          let next := pc + 1
          markDirectFast p n next (bs.set next)
        | 19 => markDirectFast p n (pc + 1) bs
        | 20 => markDirectFast p n (pc + 1) bs
        | 21 => markDirectFast p n (pc + 1) bs
        | 22 => markDirectFast p n (pc + 1) bs
        | 23 => markDirectFast p n (pc + 1) bs
        | 24 => markDirectFast p n (pc + 1) bs
        | 25 => markDirectFast p n (pc + 1) bs
        | 26 => markDirectFast p n (pc + 1) bs
        | 27 => markDirectFast p n (pc + 1) bs
        | 28 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 2
          markDirectFast p n next (((bs.set next).set (jumpTargetPc (pc + 1) off)).set (pc + 2))
        | _ =>
          let span := IrOpView.byte2 lo
          let stride0 := if span.toNat == 0 then 1 else span.toNat
          let next := pc + stride0
          match MacroKind.ofU8 (IrOpView.byte1 lo) with
          | .pubkeyEqBranch =>
            let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
            let stride := if span == 0 then 1 else span.toNat
            let off := Int16.ofUInt16 (IrOpView.word1 hi).toUInt16
            let tgt := ((pc : Int) + (stride : Int) + off.toInt).toNat
            markDirectFast p n next (((bs.set next).set tgt).set (pc + stride))
          | _ =>
            markDirectFast p n next bs
      else
        markDirectFast p n (pc + 1) bs

/-- A slot is what its two words say. -/
theorem getSlot_eq_words (p : PackedIrProg) (pc : Nat) :
    p.getSlot pc =
      if 16 * pc + 16 ≤ p.slots.size then
        IrOpView.decodeSlot (FastByteSlab.baReadU64LE p.slots (16 * pc))
                            (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))
      else .empty := by
  unfold PackedIrProg.getSlot
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  by_cases h : 16 * pc + 16 ≤ p.slots.size
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; rfl

theorem emptySlotFast_eq (p : PackedIrProg) (pc : Nat) :
    emptySlotFast p pc = (p.getSlot pc == .empty) := by
  unfold emptySlotFast
  rw [getSlot_eq_words]
  split
  · generalize FastByteSlab.baReadU64LE p.slots (16 * pc) = lo
    generalize FastByteSlab.baReadU64LE p.slots (16 * pc + 8) = hi
    unfold IrOpView.decodeSlot
    split
    all_goals first
      | (rename_i h; rw [h]; rfl)
      | (rename_i h _; exact (beq_eq_false_iff_ne.mpr h).trans rfl)
      | (rename_i h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact (beq_eq_false_iff_ne.mpr h).trans rfl)
  · rfl

private theorem starts_callImm_fold (p : PackedIrProg) (pc : Nat) (tgt : UInt32) (bs : BitSet) :
    (starts p pc (.callImm tgt)).foldl BitSet.set (bs.set (pc + 1)) =
      (if emptySlotFast p tgt.toNat then bs.set (pc + 1) else (bs.set (pc + 1)).set tgt.toNat).set (pc + 1) := by
  rw [emptySlotFast_eq]
  show (if p.getSlot tgt.toNat == .empty then [pc + 1] else [tgt.toNat, pc + 1]).foldl BitSet.set _ = _
  split <;> rfl

@[csimp] theorem markDirect_eq_fast : @markDirect = @markDirectFast := by
  funext p n pc bs
  induction n generalizing pc bs with
  | zero => rfl
  | succ n ih =>
    unfold markDirect markDirectFast
    by_cases hge : pc ≥ p.numSlots
    · simp [hge]
    · simp only [hge, ↓reduceIte, getSlot_eq_words]
      by_cases hsz : 16 * pc + 16 ≤ p.slots.size
      · simp only [hsz, ↓reduceIte]
        generalize FastByteSlab.baReadU64LE p.slots (16 * pc) = lo
        generalize FastByteSlab.baReadU64LE p.slots (16 * pc + 8) = hi
        unfold IrOpView.decodeSlot
        generalize IrOpView.byte0 lo = tag
        split
        all_goals try exact ih _ _
        all_goals try exact (congrArg (markDirect p n (pc + 1)) (starts_callImm_fold p pc _ bs)).trans (ih _ _)
        symm
        split
        all_goals try contradiction
        symm
        generalize MacroKind.ofU8 (IrOpView.byte1 lo) = mk
        cases mk <;> exact ih _ _
      · simp only [hsz, ↓reduceIte]
        exact ih _ _

#trjitt_verify_axioms markDirect_eq_fast

/-! The marks on the bytes alone: a set as a record is made anew at every mark. -/

@[inline] def setBit (bytes : ByteArray) (idx : Nat) : ByteArray :=
  let byteIdx := idx / 8
  if byteIdx < bytes.size then bytes.set! byteIdx (bytes.get! byteIdx ||| ((1 : UInt8) <<< (idx % 8).toUInt8)) else bytes

theorem set_eq (bs : BitSet) (idx : Nat) : bs.set idx = ⟨bs.numBits, setBit bs.bytes idx⟩ := by
  unfold BitSet.set setBit
  dsimp only
  split <;> rfl

private def markBytes (p : PackedIrProg) : Nat → Nat → ByteArray → ByteArray
  | 0, _, bs => bs
  | n + 1, pc, bs =>
    if pc ≥ p.numSlots then bs
    else
      let base := 16 * pc
      if base + 16 ≤ p.slots.size then
        let lo := FastByteSlab.baReadU64LE p.slots base
        match IrOpView.byte0 lo with
        | 0  => markBytes p n (pc + 1) bs
        | 1  => markBytes p n (pc + 1) bs
        | 2  => markBytes p n (pc + 1) bs
        | 3  => markBytes p n (pc + 1) bs
        | 4  => markBytes p n (pc + 1) bs
        | 5  => markBytes p n (pc + 1) bs
        | 6  => markBytes p n (pc + 2) bs
        | 7  => markBytes p n (pc + 1) bs
        | 8  => markBytes p n (pc + 1) bs
        | 9  => markBytes p n (pc + 1) bs
        | 10 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markBytes p n next (setBit (setBit bs next) (jumpTargetPc pc off))
        | 11 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markBytes p n next (setBit (setBit (setBit bs next) (jumpTargetPc pc off)) (pc + 1))
        | 12 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markBytes p n next (setBit (setBit (setBit bs next) (jumpTargetPc pc off)) (pc + 1))
        | 13 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markBytes p n next (setBit (setBit (setBit bs next) (jumpTargetPc pc off)) (pc + 1))
        | 14 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 1
          markBytes p n next (setBit (setBit (setBit bs next) (jumpTargetPc pc off)) (pc + 1))
        | 15 =>
          let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
          let tgt := (IrOpView.word0 hi).toNat
          let next := pc + 1
          let bs := setBit bs next
          markBytes p n next (setBit (if emptySlotFast p tgt then bs else setBit bs tgt) (pc + 1))
        | 16 =>
          let next := pc + 1
          markBytes p n next (setBit (setBit bs next) (pc + 1))
        | 17 =>
          let next := pc + 1
          markBytes p n next (setBit bs next)
        | 18 =>
          let next := pc + 1
          markBytes p n next (setBit bs next)
        | 19 => markBytes p n (pc + 1) bs
        | 20 => markBytes p n (pc + 1) bs
        | 21 => markBytes p n (pc + 1) bs
        | 22 => markBytes p n (pc + 1) bs
        | 23 => markBytes p n (pc + 1) bs
        | 24 => markBytes p n (pc + 1) bs
        | 25 => markBytes p n (pc + 1) bs
        | 26 => markBytes p n (pc + 1) bs
        | 27 => markBytes p n (pc + 1) bs
        | 28 =>
          let off := Int16.ofUInt16 (IrOpView.half2 lo)
          let next := pc + 2
          markBytes p n next (setBit (setBit (setBit bs next) (jumpTargetPc (pc + 1) off)) (pc + 2))
        | _ =>
          let span := IrOpView.byte2 lo
          let stride0 := if span.toNat == 0 then 1 else span.toNat
          let next := pc + stride0
          match MacroKind.ofU8 (IrOpView.byte1 lo) with
          | .pubkeyEqBranch =>
            let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
            let stride := if span == 0 then 1 else span.toNat
            let off := Int16.ofUInt16 (IrOpView.word1 hi).toUInt16
            let tgt := ((pc : Int) + (stride : Int) + off.toInt).toNat
            markBytes p n next (setBit (setBit (setBit bs next) tgt) (pc + stride))
          | _ =>
            markBytes p n next bs
      else
        markBytes p n (pc + 1) bs

private theorem markBytes_eq (p : PackedIrProg) : ∀ n pc (bs : BitSet), markDirectFast p n pc bs = ⟨bs.numBits, markBytes p n pc bs.bytes⟩
  | 0, _, _ => rfl
  | n + 1, pc, bs => by
    have ih := markBytes_eq p n
    unfold markDirectFast markBytes
    split
    · rfl
    · dsimp only
      split
      · split
        all_goals try (rw [ih]; simp only [set_eq]; done)
        all_goals first
          | exact ih _ _
          | (rw [ih]; simp only [set_eq]; split <;> rfl)
          | (generalize MacroKind.ofU8 (IrOpView.byte1 (FastByteSlab.baReadU64LE p.slots (16 * pc))) = kind
             cases kind <;> first | exact ih _ _ | (rw [ih]; simp only [set_eq]))
      · exact ih _ _

/-! Most slots mark nothing. The scan over them keeps the slot in a register. -/

/-- The tags with a mark: 10 to 18, 28, and the macros. -/
@[inline] private def loud (t : UInt8) : Bool := t ≥ 28 || (t ≥ 10 && t ≤ 18)

/-- The next slot from `pc` on with a mark, before slot `n`. -/
private def hush (slots : ByteArray) (n : UInt32) : Nat → UInt32 → UInt32
  | 0, pc => pc
  | k + 1, pc =>
    if pc < n then
      let t := IrOpView.byte0 (FastByteSlab.baReadU64LE slots (pc.toUInt64 <<< 4).toNat)
      if loud t then pc else hush slots n k (if t == 6 then pc + 2 else pc + 1)
    else pc

/-- How far the operation in `lo` goes. -/
@[inline] private def paces (lo : UInt64) : Nat :=
  let t := IrOpView.byte0 lo
  if t == 6 || t == 28 then 2 else if t < 29 then 1 else
  let s := (IrOpView.byte2 lo).toNat
  if s == 0 then 1 else s

/-- The marks of one slot. -/
private def markAt (p : PackedIrProg) (pc : Nat) (bs : ByteArray) : ByteArray :=
  let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
  let t := IrOpView.byte0 lo
  if t == 11 || t == 12 || t == 13 || t == 14 then setBit (setBit (setBit bs (pc + 1)) (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)))) (pc + 1)
  else if t == 10 then setBit (setBit bs (pc + 1)) (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)))
  else if t == 15 then
    let tgt := (IrOpView.word0 (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))).toNat
    let bs := setBit bs (pc + 1)
    setBit (if emptySlotFast p tgt then bs else setBit bs tgt) (pc + 1)
  else if t == 16 then setBit (setBit bs (pc + 1)) (pc + 1)
  else if t == 17 || t == 18 then setBit bs (pc + 1)
  else if t == 28 then setBit (setBit (setBit bs (pc + 2)) (jumpTargetPc (pc + 1) (Int16.ofUInt16 (IrOpView.half2 lo)))) (pc + 2)
  else if t ≥ 29 then
    match MacroKind.ofU8 (IrOpView.byte1 lo) with
    | .pubkeyEqBranch =>
      let next := pc + paces lo
      let stride := if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat
      let off := Int16.ofUInt16 (IrOpView.word1 (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))).toUInt16
      setBit (setBit (setBit bs next) ((pc : Int) + (stride : Int) + off.toInt).toNat) (pc + stride)
    | _ => bs
  else bs

/-- `markBytes` from mark to mark. -/
private def markGo (p : PackedIrProg) (n : UInt32) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, bs => bs
  | k + 1, pc, bs =>
    let q := hush p.slots n p.numSlots pc
    if q < n then markGo p n k (q + (paces (FastByteSlab.baReadU64LE p.slots (q.toUInt64 <<< 4).toNat)).toUInt32) (markAt p q.toNat bs) else bs

private def markFast (p : PackedIrProg) (n pc : Nat) (bs : ByteArray) : ByteArray :=
  if p.numSlots < 2 ^ 31 && p.slots.size % 16 == 0 && n == p.numSlots && pc == 0 then markGo p p.numSlots.toUInt32 n 0 bs else markBytes p n pc bs

private theorem u8_all {q : UInt8 → Prop} (h : ∀ i : Fin 256, q (UInt8.ofNat i.val)) (t : UInt8) : q t := by
  have := h ⟨t.toNat, t.toNat_lt⟩
  rwa [show UInt8.ofNat t.toNat = t from UInt8.ofNat_toNat] at this

private theorem paces_pos (lo : UInt64) : 1 ≤ paces lo ∧ paces lo ≤ 255 := by
  have := (IrOpView.byte2 lo).toNat_lt
  unfold paces
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rename_i h; have : (IrOpView.byte2 lo).toNat ≠ 0 := by simpa using h
        omega

private theorem mark_step (p : PackedIrProg) (hz : p.slots.size % 16 = 0) (k pc : Nat) (bs : ByteArray) (h : pc < p.numSlots) :
    markBytes p (k + 1) pc bs = markBytes p k (pc + paces (FastByteSlab.baReadU64LE p.slots (16 * pc))) (markAt p pc bs) := by
  rw [markBytes, ite_eq_right (by omega)]
  dsimp only
  split
  · unfold markAt paces
    dsimp only
    generalize FastByteSlab.baReadU64LE p.slots (16 * pc) = lo
    generalize IrOpView.byte0 lo = t
    split
    all_goals first
      | rfl
      | skip
    rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    have hge : t ≥ 29 := by
      refine u8_all (q := fun t => t ≥ 29 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨
        t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28) (by decide +kernel) t |>.resolve_right ?_
      rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> contradiction
    have hlt : ¬ t < 29 := UInt8.not_lt.mpr hge
    have n : ∀ x : UInt8, x < 29 → (t == x) = false := fun x hx => beq_eq_false_iff_ne.mpr fun e => hlt (by rw [e]; exact hx)
    simp only [n 6 (by decide), n 28 (by decide), n 11 (by decide), n 12 (by decide), n 13 (by decide), n 14 (by decide), n 10 (by decide), n 15 (by decide), n 16 (by decide),
      n 17 (by decide), n 18 (by decide), hlt, hge, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    generalize MacroKind.ofU8 (IrOpView.byte1 lo) = kind
    cases kind <;> rfl
  · rename_i hs
    have h0 : FastByteSlab.baReadU64LE p.slots (16 * pc) = 0 := by unfold FastByteSlab.baReadU64LE; rw [ite_eq_right (by omega)]
    unfold markAt
    rw [h0]; rfl

private theorem mark_end (p : PackedIrProg) (k pc : Nat) (bs : ByteArray) (h : p.numSlots ≤ pc) : markBytes p k pc bs = bs := by
  cases k with
  | zero => rfl
  | succ k => rw [markBytes, ite_eq_left h]

private theorem mark_fuel (p : PackedIrProg) (hz : p.slots.size % 16 = 0) : ∀ (k k' pc : Nat) (bs : ByteArray), p.numSlots - pc ≤ k → p.numSlots - pc ≤ k' →
    markBytes p k pc bs = markBytes p k' pc bs
  | 0, k', pc, bs, h, _ => by rw [mark_end p k' pc bs (by omega)]; rfl
  | k + 1, 0, pc, bs, _, h => by rw [mark_end p (k + 1) pc bs (by omega)]; rfl
  | k + 1, k' + 1, pc, bs, h, h' => by
    by_cases hp : pc < p.numSlots
    · have := paces_pos (FastByteSlab.baReadU64LE p.slots (16 * pc))
      rw [mark_step p hz k pc bs hp, mark_step p hz k' pc bs hp]
      exact mark_fuel p hz k k' _ _ (by omega) (by omega)
    · rw [mark_end p _ pc bs (by omega), mark_end p _ pc bs (by omega)]

private theorem word_off (pc : UInt32) : (pc.toUInt64 <<< 4).toNat = 16 * pc.toNat := by
  have := pc.toNat_lt
  rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]
  omega

private theorem hush_spec (p : PackedIrProg) (hn : p.numSlots < 2 ^ 31) (hz : p.slots.size % 16 = 0) (bs : ByteArray) : ∀ (k : Nat) (pc : UInt32), p.numSlots - pc.toNat ≤ k →
    pc.toNat ≤ (hush p.slots p.numSlots.toUInt32 k pc).toNat ∧
    markBytes p p.numSlots pc.toNat bs = markBytes p p.numSlots (hush p.slots p.numSlots.toUInt32 k pc).toNat bs
  | 0, pc, _ => ⟨Nat.le_refl _, rfl⟩
  | k + 1, pc, h => by
    have en : p.numSlots.toUInt32.toNat = p.numSlots := Nat.mod_eq_of_lt (by omega)
    unfold hush
    split
    · rename_i hlt
      have hlt := UInt32.lt_iff_toNat_lt.mp hlt
      rw [en] at hlt
      dsimp only
      split
      · exact ⟨Nat.le_refl _, rfl⟩
      · rename_i hl
        rw [word_off] at hl ⊢
        have step : ∀ q : UInt32, q.toNat = pc.toNat + paces (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) → pc.toNat ≤ (hush p.slots p.numSlots.toUInt32 k q).toNat ∧
            markBytes p p.numSlots pc.toNat bs = markBytes p p.numSlots (hush p.slots p.numSlots.toUInt32 k q).toNat bs := fun q hq => by
          have pp := paces_pos (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat))
          obtain ⟨h1, h2⟩ := hush_spec p hn hz bs k q (by omega)
          refine ⟨by omega, ?_⟩
          rw [← h2, hq]
          obtain ⟨m, hm⟩ : ∃ m, p.numSlots = m + 1 := ⟨p.numSlots - 1, by omega⟩
          have e : markAt p pc.toNat bs = bs := by
            unfold markAt
            dsimp only
            generalize IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) = t at hl
            have q := u8_all (q := fun t => ¬ loud t = true → (t == 11 || t == 12 || t == 13 || t == 14) = false ∧ (t == 10) = false ∧ (t == 15) = false ∧ (t == 16) = false ∧
              (t == 17 || t == 18) = false ∧ (t == 28) = false ∧ ¬ t ≥ 29) (by decide +kernel) t hl
            obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q
            simp only [q1, q2, q3, q4, q5, q6, q7, Bool.false_eq_true, ↓reduceIte]
          rw [mark_fuel p hz p.numSlots (m + 1) _ _ (by omega) (by omega), mark_step p hz m _ _ hlt, e]
          exact mark_fuel p hz _ _ _ _ (by omega) (by omega)
        have pc2 : (pc + 2).toNat = pc.toNat + 2 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 2 < _; omega)
        have pc1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
        have pv : paces (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) = if IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) == 6 then 2 else 1 := by
          unfold paces
          dsimp only
          generalize IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) = t at hl
          have q := u8_all (q := fun t => ¬ loud t = true → (t == 28) = false ∧ t < 29) (by decide +kernel) t hl
          rw [q.1, Bool.or_false, ite_eq_left q.2]
        split
        · rename_i h6; exact step _ (by rw [pc2, pv, ite_eq_left h6])
        · rename_i h6; exact step _ (by rw [pc1, pv, ite_eq_right h6])
    · exact ⟨Nat.le_refl _, rfl⟩

private theorem markGo_eq (p : PackedIrProg) (hn : p.numSlots < 2 ^ 31) (hz : p.slots.size % 16 = 0) : ∀ (k : Nat) (pc : UInt32) (bs : ByteArray), p.numSlots - pc.toNat ≤ k →
    markGo p p.numSlots.toUInt32 k pc bs = markBytes p p.numSlots pc.toNat bs
  | 0, pc, bs, h => (mark_end p _ _ _ (by omega)).symm
  | k + 1, pc, bs, h => by
    have en : p.numSlots.toUInt32.toNat = p.numSlots := Nat.mod_eq_of_lt (by omega)
    obtain ⟨h1, h2⟩ := hush_spec p hn hz bs p.numSlots pc (by omega)
    rw [h2]
    unfold markGo
    dsimp only
    generalize hush p.slots p.numSlots.toUInt32 p.numSlots pc = q at h1
    split
    · rename_i hlt
      have hlt := UInt32.lt_iff_toNat_lt.mp hlt
      rw [en] at hlt
      rw [word_off]
      have pp := paces_pos (FastByteSlab.baReadU64LE p.slots (16 * q.toNat))
      have eq : (q + (paces (FastByteSlab.baReadU64LE p.slots (16 * q.toNat))).toUInt32).toNat = q.toNat + paces (FastByteSlab.baReadU64LE p.slots (16 * q.toNat)) := by
        rw [UInt32.toNat_add, show (paces (FastByteSlab.baReadU64LE p.slots (16 * q.toNat))).toUInt32.toNat = _ from Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [markGo_eq p hn hz k _ _ (by rw [eq]; omega), eq]
      obtain ⟨m, hm⟩ : ∃ m, p.numSlots = m + 1 := ⟨p.numSlots - 1, by omega⟩
      rw [mark_fuel p hz p.numSlots (m + 1) q.toNat bs (by omega) (by omega), mark_step p hz m _ _ hlt]
      exact mark_fuel p hz _ _ _ _ (by omega) (by omega)
    · rename_i hge
      exact (mark_end p _ _ _ (by rw [← en]; exact Nat.not_lt.mp fun h => hge (UInt32.lt_iff_toNat_lt.mpr h))).symm

@[csimp] private theorem markBytes_eq_fast : @markBytes = @markFast := by
  funext p n pc bs
  unfold markFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩ := h
    exact (markGo_eq p h1 h2 _ 0 bs (by omega)).symm
  · rfl

#trjitt_verify_axioms markBytes_eq_fast

/-- Direct code layout, retaining every canonical rejoin in the source map. -/
def directView (p : PackedIrProg) : PackedIrProg :=
  { p with leaders := markDirect p p.numSlots 0 (p.leaders.set p.entryPc) }

def directViewFast (p : PackedIrProg) : PackedIrProg :=
  let b := p.leaders.bytes
  { p with leaders := ⟨p.leaders.numBits, markBytes p p.numSlots 0 (setBit (b.extract 0 b.size) p.entryPc)⟩ }

@[csimp] theorem directView_eq_fast : @directView = @directViewFast := by
  funext p
  unfold directView directViewFast
  dsimp only
  rw [markDirect_eq_fast, markBytes_eq, set_eq, ByteArray.extract_zero_size]

#trjitt_verify_axioms directView_eq_fast

theorem directView_keeps (p : PackedIrProg) (i : Nat) (h : p.isLeader i = true) :
    (directView p).isLeader i = true := by
  have mono : ∀ n pc (bs : BitSet), bs.test i = true → (markDirect p n pc bs).test i = true := by
    intro n
    induction n with
    | zero => exact fun _ _ hb => hb
    | succ n ih =>
      intro pc bs hb
      rw [markDirect]
      split
      · exact hb
      apply ih
      split
      · suffices ∀ (l : List Nat) (m : BitSet), m.test i = true →
            (l.foldl BitSet.set m).test i = true from this _ _ (BitSet.test_set_mono _ _ _ hb)
        intro l
        induction l with
        | nil => exact fun _ hm => hm
        | cons k l ihl => exact fun _ hm => ihl _ (BitSet.test_set_mono _ k _ hm)
      · exact hb
  exact mono _ _ _ (BitSet.test_set_mono _ _ _ h)

#trjitt_verify_axioms directView_keeps

/-- Visit each in-range slot at most once. An unexpected indirect call or
    exhausted budget disables pruning. Out-of-range edges halt at the stubs. -/
def walk (p : PackedIrProg) : Nat → List Nat → BitSet → Option BitSet
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, pc :: todo, seen =>
    if pc < p.numSlots ∧ seen.test pc = false then
      let op := p.getSlot pc
      if op matches .callReg _ then none
      else walk p fuel (successors pc op ++ todo) (seen.set pc)
    else walk p fuel todo seen

def mask (p : PackedIrProg) (cfg : CfgSummary) : Option BitSet :=
  walk p (2 * p.numSlots + 1) [p.entryPc] (BitSet.empty p.numSlots)

/-- Zero-list, zero-`IrOpView`-boxing structurally-recursive `Array Nat` worklist DFS. -/
def walkStackLoop (p : PackedIrProg) : Nat → Array Nat → BitSet → Option BitSet
  | 0, todo, seen =>
    if todo.size = 0 then some seen else none
  | fuel' + 1, todo, seen =>
    if h0 : todo.size = 0 then
      some seen
    else
      let pc := todo[todo.size - 1]'(by omega)
      let todo0 := todo.pop
      if pc < p.numSlots && !seen.test pc then
        let seen' := seen.set pc
        let base := 16 * pc
        if base + 16 ≤ p.slots.size then
          let lo := FastByteSlab.baReadU64LE p.slots base
          match IrOpView.byte0 lo with
          | 0  => walkStackLoop p fuel' todo0 seen'
          | 1  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 2  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 3  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 4  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 5  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 6  => walkStackLoop p fuel' (todo0.push (pc + 2)) seen'
          | 7  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 8  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 9  => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 10 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' (todo0.push (jumpTargetPc pc off)) seen'
          | 11 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' ((todo0.push (pc + 1)).push (jumpTargetPc pc off)) seen'
          | 12 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' ((todo0.push (pc + 1)).push (jumpTargetPc pc off)) seen'
          | 13 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' ((todo0.push (pc + 1)).push (jumpTargetPc pc off)) seen'
          | 14 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' ((todo0.push (pc + 1)).push (jumpTargetPc pc off)) seen'
          | 15 =>
            let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
            walkStackLoop p fuel' ((todo0.push (pc + 1)).push (IrOpView.word0 hi).toNat) seen'
          | 16 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 17 => none
          | 18 => walkStackLoop p fuel' todo0 seen'
          | 19 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 20 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 21 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 22 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 23 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 24 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 25 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 26 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 27 => walkStackLoop p fuel' (todo0.push (pc + 1)) seen'
          | 28 =>
            let off := Int16.ofUInt16 (IrOpView.half2 lo)
            walkStackLoop p fuel' ((todo0.push (pc + 2)).push (jumpTargetPc (pc + 1) off)) seen'
          | _ =>
            let span := IrOpView.byte2 lo
            let stride0 := if span.toNat == 0 then 1 else span.toNat
            match MacroKind.ofU8 (IrOpView.byte1 lo) with
            | .pubkeyEqBranch =>
              let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
              let stride := if span == 0 then 1 else span.toNat
              let off := Int16.ofUInt16 (IrOpView.word1 hi).toUInt16
              let tgt := ((pc : Int) + (stride : Int) + off.toInt).toNat
              walkStackLoop p fuel' ((todo0.push (pc + stride)).push tgt) seen'
            | _ =>
              walkStackLoop p fuel' (todo0.push (pc + stride0)) seen'
        else
          walkStackLoop p fuel' todo0 seen'
      else
        walkStackLoop p fuel' todo0 seen

private theorem list_reverse_nonempty {α : Type} :
    ∀ (l : List α) (h : ¬ l.length = 0),
      l.reverse = l[l.length - 1]'(by omega) :: l.dropLast.reverse
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: zs, _ => by
    have ih := list_reverse_nonempty (y :: zs) (by simp)
    dsimp only [List.dropLast]
    rw [List.reverse_cons, ih]
    simp

private theorem array_toList_reverse_nonempty {α : Type} (a : Array α) (h : ¬ a.size = 0) :
    a.toList.reverse = a[a.size - 1]'(by omega) :: a.pop.toList.reverse := by
  cases a with
  | mk l => exact list_reverse_nonempty l h

private theorem array_push_toList_reverse {α : Type} (a : Array α) (x : α) :
    (a.push x).toList.reverse = x :: a.toList.reverse := by
  simp [Array.toList_push]

private theorem walkStackLoop_eq_walk (p : PackedIrProg) :
    ∀ fuel (todo : Array Nat) (seen : BitSet),
      walkStackLoop p fuel todo seen = walk p fuel todo.toList.reverse seen := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo seen
    unfold walkStackLoop
    by_cases h0 : todo.size = 0
    · simp only [h0, ↓reduceIte]
      have hnil : todo.toList.reverse = [] := by
        cases todo with
        | mk l =>
          change l.length = 0 at h0
          cases l <;> first | rfl | cases h0
      rw [hnil]; rfl
    · simp only [h0, ↓reduceIte]
      rw [array_toList_reverse_nonempty todo h0]; rfl
  | succ fuel' ih =>
    intro todo seen
    unfold walkStackLoop
    by_cases h0 : todo.size = 0
    · simp only [h0, ↓reduceDIte]
      have hnil : todo.toList.reverse = [] := by
        cases todo with
        | mk l =>
          change l.length = 0 at h0
          cases l <;> first | rfl | cases h0
      rw [hnil]; rfl
    · simp only [h0, ↓reduceDIte]
      rw [array_toList_reverse_nonempty todo h0]
      dsimp only [walk]
      generalize todo[todo.size - 1]'(by omega) = pc
      generalize todo.pop = todo0
      have hcond : (pc < p.numSlots && !seen.test pc) = decide (pc < p.numSlots ∧ seen.test pc = false) := by
        cases ht : seen.test pc <;> simp
      rw [hcond]
      by_cases hc : pc < p.numSlots ∧ seen.test pc = false
      · simp only [hc.1, hc.2, and_self, decide_true, ↓reduceIte, getSlot_eq_words]
        by_cases hsz : 16 * pc + 16 ≤ p.slots.size
        · simp only [hsz, ↓reduceIte]
          generalize FastByteSlab.baReadU64LE p.slots (16 * pc) = lo
          generalize FastByteSlab.baReadU64LE p.slots (16 * pc + 8) = hi
          split
          all_goals try (
            rename_i htag
            unfold IrOpView.decodeSlot
            rw [htag]
            try rw [ih]
            try rw [array_push_toList_reverse]
            try rw [array_push_toList_reverse]
            rfl)
          · have hdec : IrOpView.decodeSlot lo hi =
                let cuPack := IrOpView.byte3 lo
                let r01 := IrOpView.half2 lo
                let r23 := IrOpView.half3 lo
                .macroOp (MacroKind.ofU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo)
                  (cuPack &&& 0x0F) (cuPack >>> 4) r01.toUInt8 (r01 >>> 8).toUInt8
                  r23.toUInt8 (r23 >>> 8).toUInt8 (IrOpView.word0 hi) (IrOpView.word1 hi) := by
              unfold IrOpView.decodeSlot
              split <;> first | rfl | contradiction
            rw [hdec]
            generalize MacroKind.ofU8 (IrOpView.byte1 lo) = mk
            cases mk <;> (
              dsimp only
              rw [ih]
              try rw [array_push_toList_reverse]
              try rw [array_push_toList_reverse]
              rfl)
        · simp only [hsz, ↓reduceIte]
          dsimp only [successors, List.nil_append]
          exact ih todo0 (seen.set pc)
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih todo0 seen

def maskFast (p : PackedIrProg) (_cfg : CfgSummary) : Option BitSet :=
  walkStackLoop p (2 * p.numSlots + 1) ((Array.mkEmpty 256).push p.entryPc) (BitSet.empty p.numSlots)

@[csimp] theorem mask_eq_fast : @mask = @maskFast := by
  funext p cfg
  unfold mask maskFast
  rw [walkStackLoop_eq_walk]
  rfl

#trjitt_verify_axioms mask_eq_fast

@[inline] def keep (mask : Option BitSet) (pc : Nat) : Bool :=
  match mask with
  | none => true
  | some seen => seen.test pc

end Trjitt.Backend.Reach
