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
