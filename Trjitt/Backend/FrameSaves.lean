/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.FlatSlab
import Trjitt.Backend.Partition
import Trjitt.Backend.Reach

/-!
# What the frame of a direct call has to hold

A callee gives back `r6..r9` and the frame pointer, so its frame needs room for the ones its own code writes: what it calls
gives them back itself. The prologue saves and every `exit` restores, so the two have to agree on how many: a code for every
slot, the same for all slots that local control flow connects. Compilers take `r6` first, so the code counts registers in that
order and does not list them. It also says whether an `exit` there can end the program, which only code connected to the entry
can.

`find` proposes the codes and nothing is proved about it. `check` accepts them or not; with `all` everywhere every program is
right.
-/

namespace Trjitt.Backend.FrameSaves

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. Codes -/

/-- How many of `r6, r7, r8, r9` and the frame pointer a frame holds. -/
@[inline] def count (c : UInt8) : Nat := min (c &&& 7).toNat 5

/-- An `exit` may find the call stack empty. -/
@[inline] def outer (c : UInt8) : Bool := 8 ≤ c

/-- All five registers, and any `exit` may be the last. -/
abbrev all : UInt8 := 13

/-- The code at slot `pc` of a table. -/
@[inline] def codeAt (codes : ByteArray) (pc : Nat) : UInt8 := if h : pc < codes.size then codes[pc] else all

/-- What a frame needs to hold for a write to register `r`. -/
@[inline] def rank (r : Reg) : Nat := if r < 6 then 0 else if r < 11 then r.toNat - 5 else 5

/-- What it needs to hold for the writes of an operation. A call writes none itself. A syscall may write `r6..r9`:
    `TargetSyscallWf` promises `r10` alone. -/
def touch : IrOpView → Nat
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .endian _ d | .lddw d _ | .ldx _ d _ _
  | .fastFrameLoad _ d _ | .fastWinLoad _ _ d _ _ _ | .fusedCmpBranch _ _ _ _ d _ _ _ _ => rank d
  | .frameBump _ => 5
  | .callSyscall _ => 4
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .winLoadPair64 => max (rank r1) (rank r2)
    | .u128Add | .u128Sub => max (rank r0) (rank r1)
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => rank r0
  | _ => 0

/-- Where control goes inside the function. A call comes back to the slot behind it. -/
def next (pc : Nat) : IrOpView → List Nat
  | .callImm _ | .callReg _ => [pc + 1]
  | op => Reach.successors pc op

/-! ## 2. The check -/

/-- What a call that returns to slot `q` leaves in the frame. Every call but a direct one saves all. -/
@[inline] def site (p : PackedIrProg) (M : Nat → UInt8) (q : Nat) : Nat :=
  match p.getSlot (q - 1) with
  | .callImm t => count (M t.toNat)
  | _ => 5

/-- The code of slot `pc` allows for operation `op`, and holds wherever `op` leads. -/
@[inline] def fits (p : PackedIrProg) (M : Nat → UInt8) (pc : Nat) (op : IrOpView) : Bool :=
  decide (touch op ≤ count (M pc)) && (next pc op).all fun i => decide (p.numSlots ≤ i) || M i == M pc

/-- `fits` for the instruction of the program's text at `pc`. A call it makes leaves the return address of slot `pc` too. -/
def textOp (p : PackedIrProg) (M : Nat → UInt8) (pc : Nat) : Bool :=
  match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
  | .error _ => true
  | .ok i =>
    let op := IrOpView.ofInsn i
    fits p M pc op &&
    match op with
    | .callImm u => if p.isLeader u.toNat then decide (count (M u.toNat) ≤ site p M (pc + 1)) else site p M (pc + 1) == 5
    | .callReg _ => site p M (pc + 1) == 5
    | _ => true

/-- The text runs from where a `callx` lands inside a block up to the next block. -/
def textFits (p : PackedIrProg) (M : Nat → UInt8) (pc : Nat) : Bool := p.isLeader pc || p.getSlot pc == .empty || textOp p M pc

/-- Every slot from `pc` down passes. -/
def checkFrom (p : PackedIrProg) (M : Nat → UInt8) (text : Bool) : Nat → Bool
  | 0 => true
  | pc + 1 =>
    let op := p.getSlot pc
    if fits p M pc op && (!text || textFits p M pc) then checkFrom p M text pc else false

/-- **The codes `M` are right for `p`.** -/
def check (p : PackedIrProg) (M : Nat → UInt8) (text : Bool) : Bool := outer (M p.entryPc) && checkFrom p M text p.numSlots

/-! ## 3. The same from the packed words

Taking a slot apart allocates its operation and the list of where it leads. These read the words. -/

/-- `touch` of the operation in the words `lo`, `hi`. -/
@[inline] def touchW (lo hi : UInt64) : Nat :=
  match IrOpView.byte0 lo with
  | 0 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 | 22 | 23 | 24 | 26 | 27 => 0
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 21 | 25 => rank (IrOpView.byte2 lo)
  | 16 => 4
  | 20 => 5
  | 28 => rank (IrOpView.half3 lo).toUInt8
  | _ => touch (IrOpView.decodeSlot lo hi)

/-- Whether `f` holds wherever the operation in the words `lo`, `hi` leads. `on` is `f (pc + 1)`. -/
@[inline] def nextW (pc : Nat) (lo hi : UInt64) (on : Bool) (f : Nat → Bool) : Bool :=
  match IrOpView.byte0 lo with
  | 0 | 18 => true
  | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 15 | 16 | 17 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => on
  | 6 => f (pc + 2)
  | 10 => f (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo)))
  | 11 | 12 | 13 | 14 => f (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo))) && on
  | 28 => f (jumpTargetPc (pc + 1) (Int16.ofUInt16 (IrOpView.half2 lo))) && f (pc + 2)
  | _ => (next pc (IrOpView.decodeSlot lo hi)).all f

/-- What an instruction of the text does, by its opcode: 1 writes its destination and goes on, 2 goes on, 3 branches, 4 jumps, 5 ends,
    6 is an `lddw`, 7 a call before version 3. 0: only the decoder knows. -/
def rawKind (ver : Version) (opc : UInt8) : UInt8 :=
  match opc with
  | 0x71 | 0x69 | 0x61 | 0x79 => if ver.moveMemClasses then 0 else 1
  | 0x73 | 0x6b | 0x63 | 0x7b | 0x72 | 0x6a | 0x62 | 0x7a => if ver.moveMemClasses then 0 else 2
  | 0x04 | 0x14 | 0x44 | 0x54 | 0x64 | 0x74 | 0xa4 | 0xb4 | 0xc4 | 0x0c | 0x1c | 0x2c | 0x3c | 0x4c | 0x5c | 0x6c | 0x7c | 0x9c | 0xac | 0xbc | 0xcc
  | 0x07 | 0x17 | 0x47 | 0x57 | 0x67 | 0x77 | 0xa7 | 0xb7 | 0xc7 | 0x0f | 0x1f | 0x4f | 0x5f | 0x6f | 0x7f | 0xaf | 0xbf | 0xcf => 1
  | 0x24 | 0x34 | 0x94 => if ver.enablePqr then 0 else 1
  | 0x84 => if ver.disableNeg then 0 else 1
  | 0x27 | 0x37 | 0x87 | 0x97 | 0x2f | 0x3f | 0x9f => if ver.moveMemClasses then 2 else 1
  | 0x15 | 0x25 | 0x35 | 0x45 | 0x55 | 0x65 | 0x75 | 0xa5 | 0xb5 | 0xc5 | 0xd5
  | 0x1d | 0x2d | 0x3d | 0x4d | 0x5d | 0x6d | 0x7d | 0xad | 0xbd | 0xcd | 0xdd => 3
  | 0x05 => 4
  | 0x95 => 5
  | 0x18 => if ver.disableLddw then 0 else 6
  | 0x85 => if ver.staticSyscalls then 0 else 7
  | _ => 0

/-- `rawKind` of every opcode, a byte each. -/
private def kinds (v : Version) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 256 => rawKind v i.val.toUInt8⟩

-- Separate constants keep the compiler from combining the four arms
-- into a call to `kinds v` at every slot.
private def kindsV0 := kinds .v0
private def kindsV1 := kinds .v1
private def kindsV2 := kinds .v2
private def kindsV3 := kinds .v3

@[inline] private def opcodeKinds (v : Version) : ByteArray :=
  match v with
  | .v0 => kindsV0
  | .v1 => kindsV1
  | .v2 => kindsV2
  | .v3 => kindsV3

@[inline] private def lookupKind (v : Version) (op : UInt8) : UInt8 :=
  (opcodeKinds v).get! op.toNat

@[csimp] private theorem rawKind_eq_lookup : rawKind = lookupKind := by
  funext v op
  have same : opcodeKinds v = kinds v := by cases v <;> rfl
  unfold lookupKind
  rw [same]
  change _ = (Array.ofFn fun i : Fin 256 => rawKind v i.val.toUInt8)[op.toNat]!
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact op.toNat_lt), Array.getElem_ofFn]
  simp

#trjitt_verify_axioms rawKind_eq_lookup

@[inline] def rawOpc (w : UInt64) : UInt8 := w.toUInt32.toUInt8
@[inline] def rawDst (w : UInt64) : UInt8 := (w.toUInt32 >>> 8).toUInt8 &&& 15
@[inline] def rawSrc (w : UInt64) : UInt8 := ((w.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15
@[inline] def rawOff (w : UInt64) : Int16 := Int16.ofUInt16 (w.toUInt32 >>> 16).toUInt16
@[inline] def rawImm (w : UInt64) : UInt32 := (w >>> 32).toUInt32

/-- Where an internal call of the text at `pc` goes; it is no instruction when that is outside of the text. -/
@[inline] def rawCall (pc : Nat) (w : UInt64) : Int := (pc : Int) + 1 + (Int32.ofUInt32 (rawImm w)).toInt

/-- There is no slot `i`, or its code is `c`. -/
@[inline] def same (p : PackedIrProg) (codes : ByteArray) (c : UInt8) (i : Nat) : Bool := decide (p.numSlots ≤ i) || codeAt codes i == c

/-- `site` for the slot with the words `lo`, `hi`. -/
@[inline] def siteW (codes : ByteArray) (lo hi : UInt64) : Nat :=
  if IrOpView.byte0 lo == 15 then count (codeAt codes (IrOpView.word0 hi).toNat) else 5

/-- `textOp` for a table of codes. A function of its own, or every slot allocates the closure of the table. -/
@[noinline] def textRare (p : PackedIrProg) (codes : ByteArray) (pc : Nat) : Bool := textOp p (codeAt codes) pc

/-- `textOp`, where the slot holds the words `lo`, `hi`, its code is `c`, and `on` says whether the slot behind has the same. -/
@[inline] def textW (p : PackedIrProg) (codes : ByteArray) (pc : Nat) (lo hi : UInt64) (c : UInt8) (on : Bool) : Bool :=
  if pc * 8 + 8 ≤ p.rawText.size then
    let w := FastByteSlab.baReadU64LE p.rawText (pc * 8)
    match rawKind p.version (rawOpc w) with
    | 1 => decide (rank (rawDst w) ≤ count c) && on
    | 2 => on
    | 3 => same p codes c (jumpTargetPc pc (rawOff w)) && on
    | 4 => same p codes c (jumpTargetPc pc (rawOff w))
    | 5 => true
    | 6 =>
      if (pc + 1) * 8 + 8 ≤ p.rawText.size then
        rawOpc (FastByteSlab.baReadU64LE p.rawText ((pc + 1) * 8)) != 0 || decide (rank (rawDst w) ≤ count c) && same p codes c (pc + 2)
      else true
    | 7 =>
      if rawSrc w == 1 then
        let t := rawCall pc w
        if t < 0 || t ≥ (p.rawText.size / 8 : Nat) then true else
        let u := t.toNat.toUInt32.toNat
        on && if p.isLeader u then decide (count (codeAt codes u) ≤ siteW codes lo hi) else siteW codes lo hi == 5
      else decide (4 ≤ count c) && on
    | _ => textRare p codes pc
  else true

/-- `checkFrom` for a table of codes, where `d` is the code of the slot behind. -/
def checkW (p : PackedIrProg) (codes : ByteArray) (text : Bool) : Nat → UInt8 → Bool
  | 0, _ => true
  | pc + 1, d =>
    let c := codeAt codes pc
    if 16 * pc + 16 ≤ p.slots.size then
      let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
      let hi := FastByteSlab.baReadU64LE p.slots (16 * pc + 8)
      let on := d == c || decide (p.numSlots ≤ pc + 1)
      if decide (touchW lo hi ≤ count c) && nextW pc lo hi on (same p codes c) &&
          (!text || p.isLeader pc || IrOpView.byte0 lo == 0 || textW p codes pc lo hi c on) then checkW p codes text pc c else false
    else checkW p codes text pc c

/-- What `checkW` asks of slot `pc`. -/
@[noinline] def slotOk (p : PackedIrProg) (codes : ByteArray) (text : Bool) (pc : Nat) (c : UInt8) (on : Bool) : Bool :=
  if 16 * pc + 16 ≤ p.slots.size then
    let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
    let hi := FastByteSlab.baReadU64LE p.slots (16 * pc + 8)
    decide (touchW lo hi ≤ count c) && nextW pc lo hi on (same p codes c) &&
      (!text || p.isLeader pc || IrOpView.byte0 lo == 0 || textW p codes pc lo hi c on)
  else true

/-! ## 4. The check over the words is the check -/

theorem touchW_eq (lo hi : UInt64) : touchW lo hi = touch (IrOpView.decodeSlot lo hi) := by
  unfold touchW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | (split <;> first | rfl | contradiction)

theorem nextW_eq (pc : Nat) (lo hi : UInt64) (f : Nat → Bool) : nextW pc lo hi (f (pc + 1)) f = (next pc (IrOpView.decodeSlot lo hi)).all f := by
  have one : ∀ a : Nat, [a].all f = f a := fun a => by simp
  have two : ∀ a b : Nat, [a, b].all f = (f a && f b) := fun a b => by simp
  unfold nextW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | exact (one _).symm | exact (two _ _).symm | (split <;> first | rfl | contradiction)

theorem fitsW_eq (p : PackedIrProg) (codes : ByteArray) (pc : Nat) (lo hi : UInt64) :
    (decide (touchW lo hi ≤ count (codeAt codes pc)) &&
      nextW pc lo hi (same p codes (codeAt codes pc) (pc + 1)) (same p codes (codeAt codes pc))) =
      fits p (codeAt codes) pc (IrOpView.decodeSlot lo hi) := by
  rw [touchW_eq, nextW_eq]
  rfl

theorem siteW_eq (codes : ByteArray) (lo hi : UInt64) :
    siteW codes lo hi = match IrOpView.decodeSlot lo hi with | .callImm t => count (codeAt codes t.toNat) | _ => 5 := by
  unfold siteW IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  by_cases e : tag = 15
  · subst e; rfl
  · rw [ite_eq_right (by rw [beq_iff_eq]; exact e)]
    split
    · rename_i he
      split at he <;> first | exact absurd rfl e | cases he
    · rfl

theorem all_one (f : Nat → Bool) (a : Nat) : [a].all f = f a := by simp
theorem all_two (f : Nat → Bool) (a b : Nat) : [a, b].all f = (f a && f b) := by simp

local macro "settle" : tactic => `(tactic| (simp only [Bool.false_eq_true, ↓reduceIte, all_one, all_two, Bool.and_true, Bool.true_and, Bool.false_or,
  Bool.true_or, Nat.zero_le, decide_true, IrOpView.ofInsn, touch, next, Reach.successors, IrOpView.slotStride, List.all_nil] <;> try rfl))

set_option maxHeartbeats 1600000 in
theorem textW_eq (p : PackedIrProg) (codes : ByteArray) (pc : Nat) (lo hi : UInt64) (hs : p.getSlot pc = IrOpView.decodeSlot lo hi) :
    textW p codes pc lo hi (codeAt codes pc) (same p codes (codeAt codes pc) (pc + 1)) = textOp p (codeAt codes) pc := by
  have site_eq : site p (codeAt codes) (pc + 1) = siteW codes lo hi := by
    unfold site
    rw [Nat.add_sub_cancel, hs, siteW_eq]
  unfold textW
  by_cases hz : pc * 8 + 8 ≤ p.rawText.size
  case neg =>
    unfold textOp decodeAtWithMode
    rw [readRawWord_eq_fast]
    unfold readRawWordFast
    simp only [hz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  rw [ite_eq_left hz]
  dsimp only
  generalize hk : rawKind p.version (rawOpc (FastByteSlab.baReadU64LE p.rawText (pc * 8))) = k
  by_cases h0 : k = 0
  · subst h0; rfl
  unfold textOp decodeAtWithMode
  rw [readRawWord_eq_fast]
  unfold readRawWordFast
  simp only [hz, ↓reduceIte]
  generalize FastByteSlab.baReadU64LE p.rawText (pc * 8) = w at hk ⊢
  unfold rawOpc at hk
  generalize w.toUInt32.toUInt8 = opc at hk ⊢
  generalize p.version = ver at hk ⊢
  have F : ∀ op, fits p (codeAt codes) pc op = (decide (touch op ≤ count (codeAt codes pc)) && (next pc op).all (same p codes (codeAt codes pc))) := fun _ => rfl
  unfold rawKind at hk
  split at hk
  all_goals (try split at hk)
  all_goals (try exact absurd hk.symm h0)
  all_goals subst hk
  all_goals (try rename_i hv)
  all_goals (try rw [Bool.not_eq_true] at hv)
  all_goals (try simp only [hv, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bool.false_eq_true, ↓reduceIte, IrOpView.ofInsn, F, touch, next,
    Reach.successors, IrOpView.slotStride, all_one, all_two, Bool.and_true, Nat.zero_le, decide_true, Bool.true_and, List.all_nil])
  all_goals (try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bool.false_eq_true, ↓reduceIte, IrOpView.ofInsn, F, touch, next,
    Reach.successors, IrOpView.slotStride, all_one, all_two, Bool.and_true, Nat.zero_le, decide_true, Bool.true_and, List.all_nil])
  all_goals (try rfl)
  -- the three opcodes that move in version 2, and write their destination either way
  iterate 3
    next => cases ver.moveMemClasses <;> settle
  -- `lddw`
  next =>
    unfold rawOpc
    by_cases h2 : (pc + 1) * 8 + 8 ≤ p.rawText.size
    · simp only [h2, ↓reduceIte]
      generalize (FastByteSlab.baReadU64LE p.rawText ((pc + 1) * 8)).toUInt32.toUInt8 = o
      cases o != 0 <;> settle
    · simp only [h2, ↓reduceIte]
  -- calls before version 3
  next =>
    unfold rawSrc
    cases ((w.toUInt32 >>> 8).toUInt8 >>> 4 &&& 15) == 1
    · settle
    · unfold rawCall rawImm
      simp only [↓reduceIte]
      split
      · rfl
      · settle
        simp only [site_eq]

theorem checkW_eq (p : PackedIrProg) (codes : ByteArray) (text : Bool) :
    ∀ n d, d = codeAt codes n → checkW p codes text n d = checkFrom p (codeAt codes) text n
  | 0, _, _ => rfl
  | pc + 1, _, rfl => by
    unfold checkW checkFrom
    dsimp only
    rw [checkW_eq p codes text pc _ rfl]
    have hon : (codeAt codes (pc + 1) == codeAt codes pc || decide (p.numSlots ≤ pc + 1)) = same p codes (codeAt codes pc) (pc + 1) := Bool.or_comm _ _
    have hs := Reach.getSlot_eq_words p pc
    split
    · rename_i h
      rw [ite_eq_left h] at hs
      have he := Reach.emptySlotFast_eq p pc
      unfold Reach.emptySlotFast at he
      rw [ite_eq_left h] at he
      rw [hon, fitsW_eq, textW_eq p codes pc _ _ hs, he, ← hs]
      unfold textFits
      simp only [Bool.or_assoc]
    · rename_i h
      rw [ite_eq_right h] at hs
      have h1 : fits p (codeAt codes) pc .empty = true := by change (decide (0 ≤ count (codeAt codes pc)) && true) = true; simp
      have h2 : textFits p (codeAt codes) pc = true := by
        unfold textFits; rw [hs, show (IrOpView.empty == IrOpView.empty) = true from rfl]; simp
      rw [hs, h1, h2]
      simp

/-! ## 5. One walk

`walk` cuts the slots into pieces behind every operation that control does not run past. Of each piece it writes down where it ends and the highest register
that its operations and its text write; and an edge from the piece to every slot where it leads. So a slot is read once. `walk_spec` says that nothing is
missing: with room in the code of a piece for that register, and the same code at the other end of its edges, all its slots are right. The few slots of another
kind are written down one by one, to be asked.

Which pieces hang together, and so the codes, is a proposal; nothing is proved about that. -/

open SlotWord (get put jump among)
open FlatSlab (push rq)

@[inline] def most (a b : UInt8) : UInt8 := if a < b then b else a

/-- The tags of what goes on to the next slot: all but 0, 6, 10 to 14, 18, 28 and the macros. -/
@[inline] def goes (tag : UInt8) : Bool := among 0x0ffb83be tag

/-- `kinds`, for the opcode of the word `w`. -/
@[inline] def kindIn (K : ByteArray) (w : UInt64) : UInt8 := K.get! (rawOpc w).toNat

/-- The highest register that the macro with first word `lo` writes. -/
@[inline] def highM (lo : UInt64) : UInt8 :=
  let k := IrOpView.byte1 lo
  let r01 := IrOpView.half2 lo
  if k < 16 then (if k == 12 || k == 13 then most r01.toUInt8 (r01 >>> 8).toUInt8 else r01.toUInt8)
  else if k == 17 then most (r01 >>> 8).toUInt8 (IrOpView.half3 lo).toUInt8
  else 0

/-- The highest register that the slot with first word `lo` writes, or one of the same rank. -/
@[inline] def high (lo : UInt64) : UInt8 :=
  let tag := IrOpView.byte0 lo
  if among 0x022000fe tag then IrOpView.byte2 lo
  else if tag < 28 then (if tag == 16 then 9 else if tag == 20 then 10 else 0)
  else if tag == 28 then (IrOpView.half3 lo).toUInt8
  else highM lo

/-- Whether the text at `pc`, the word `w`, needs a look of its own beside the slot with the first word `lo`: not when it only writes and goes on
    as the slot does, or branches to the same place. -/
@[inline] def apart (kind : UInt8) (w lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  match kind with
  | 1 | 2 | 6 => tag == 10 || tag == 18
  | 3 => tag < 11 || 14 < tag || Int16.ofUInt16 (IrOpView.half2 lo) != rawOff w
  | 4 => tag != 10 || Int16.ofUInt16 (IrOpView.half2 lo) != rawOff w
  | 5 => false
  | 7 => rawSrc w == 1 || tag == 10 || tag == 18
  | _ => true

/-- The text at `pc`, the word `w`, calls what the slot calls, and that starts a block. -/
@[inline] def sameCall (p : PackedIrProg) (pc : UInt32) (lo w : UInt64) : Bool :=
  let u := pc + 1 + rawImm w
  IrOpView.byte0 lo == 15 && u == IrOpView.word0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) && p.isLeader u.toNat

/-- The text at `pc` goes on too, and writes no register beyond `h`. -/
@[inline] def calm (p : PackedIrProg) (pc : UInt32) (lo w : UInt64) (kind h : UInt8) : Bool :=
  kind == 2 || kind == 5 || (kind == 1 && rawDst w ≤ h) || (kind == 7 && (if rawSrc w == 1 then sameCall p pc lo w else 9 ≤ h))

/-- Whether the slot with first word `lo` runs on behind its own slots: an `lddw`, a macro but for the comparison of keys. -/
@[inline] def strides (lo : UInt64) : Bool := let tag := IrOpView.byte0 lo; tag == 6 || (tag ≥ 29 && IrOpView.byte1 lo != 16)

/-- Where it does. -/
@[inline] def behind (pc : UInt32) (lo : UInt64) : UInt32 :=
  if IrOpView.byte0 lo == 6 then pc + 2 else if IrOpView.byte2 lo == 0 then pc + 1 else pc + (IrOpView.byte2 lo).toUInt32

/-- What the walk writes down of a slot that is none of the most common ones, when its piece writes up to `h` so far: in the low byte the highest register now;
    256 when the slot has to be asked, and 512 when its text leads elsewhere; 1024 when there is an edge to the slot in the high half, and 2048 for one more to
    the slot behind a comparison and its branch. -/
@[noinline] def rare (p : PackedIrProg) (K : ByteArray) (text : Bool) (pc : UInt32) (lo : UInt64) (h : UInt8) : UInt64 :=
  let tag := IrOpView.byte0 lo
  let h := most h (high lo)
  let w := SlotWord.raw p pc
  let kind := kindIn K w
  let quiet := !text || tag == 0 || p.isLeader pc.toNat
  let h := if quiet then h else if kind == 1 || kind == 6 then most h (rawDst w) else if kind == 7 && rawSrc w != 1 then most h 9 else h
  if tag == 0 || tag == 18 then
    if quiet || kind == 5 then IrOpView.packHi h.toUInt32 0 else IrOpView.packHi (h.toUInt32 ||| (if apart kind w lo then 768 else 256)) 0
  else if quiet || calm p pc lo w kind h || (tag == 6 && kind == 6) then
    if goes tag then IrOpView.packHi h.toUInt32 0
    else if strides lo then IrOpView.packHi (h.toUInt32 ||| 1024) (behind pc lo)
    else if tag == 28 then IrOpView.packHi (h.toUInt32 ||| 3072) (jump (pc + 1) (IrOpView.half2 lo))
    else IrOpView.packHi (h.toUInt32 ||| (if !quiet && apart kind w lo then 768 else 256)) 0
  else IrOpView.packHi (h.toUInt32 ||| (if apart kind w lo then 768 else 256)) 0

/-- What the walk finds: the piece of each slot (a word); the pieces, each with the slot behind it and its highest register; the edges, each a slot and the
    piece that leads there; and the slots to ask, each with its piece, and the top bit when the text leads elsewhere. -/
structure Walk where
  piece : ByteArray
  recs  : ByteArray
  edges : ByteArray
  asked : ByteArray

/-- A branch whose text is the same branch. -/
@[inline] def branches (p : PackedIrProg) (K : ByteArray) (text : Bool) (pc : UInt32) (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  tag - 10 < 5 && (!text ||
    (let w := SlotWord.raw p pc
     kindIn K w == (if tag == 10 then 4 else 3) && (w.toUInt32 >>> 16).toUInt16 == IrOpView.half2 lo) || p.isLeader pc.toNat)

/-- The most common slots go on, write no register beyond `h`, and their text neither. -/
@[inline] def plain (p : PackedIrProg) (K : ByteArray) (text : Bool) (pc : UInt32) (tag h : UInt8) : Bool :=
  among 0x0fea83be tag && (!text ||
    let w := SlotWord.raw p pc
    let kind := kindIn K w
    kind == 2 || (kind == 1 && rawDst w ≤ h))

/-- Process the slot after recording its piece. The continuation is
    inlined into the walk and carries all four arrays separately. -/
@[inline] private def walkStep (p : PackedIrProg) (K : ByteArray) (text : Bool) (pc k : UInt32) (h : UInt8) (lo : UInt64)
    (piece recs edges asked : ByteArray) (nextPiece : UInt32 → UInt8 → ByteArray → ByteArray → ByteArray → ByteArray → Walk) : Walk :=
  let tag := IrOpView.byte0 lo
  let g := if among 0x022000be tag then most h (IrOpView.byte2 lo) else h
  if plain p K text pc tag g then nextPiece k g piece recs edges asked
  else if branches p K text pc lo then
    let edges := push edges (IrOpView.packHi (jump pc (IrOpView.half2 lo)) k)
    if tag == 10 then nextPiece (k + 1) 0 piece (push recs (IrOpView.packHi (pc + 1) h.toUInt32)) edges asked
    else nextPiece k h piece recs edges asked
  else
    let r := rare p K text pc lo h
    let f := IrOpView.word0 r
    let edges := if f &&& 1024 != 0 then push edges (IrOpView.packHi (IrOpView.word1 r) k) else edges
    let edges := if f &&& 2048 != 0 then push edges (IrOpView.packHi (pc + 2) k) else edges
    let asked := if f &&& 256 != 0 then push asked (IrOpView.packHi pc (k ||| ((f >>> 9) <<< 31))) else asked
    if tag == 10 || tag == 18 then nextPiece (k + 1) 0 piece (push recs (IrOpView.packHi (pc + 1) f.toUInt8.toUInt32)) edges asked
    else nextPiece k f.toUInt8 piece recs edges asked

/-- Empty slots still belong to their piece. Once the piece ID is written
    no raw text, register or control-flow check is needed for such a slot. -/
@[inline] private def skipEmpty (p : PackedIrProg) (K : ByteArray) (text : Bool) (pc k : UInt32) (h : UInt8) (lo : UInt64)
    (piece recs edges asked : ByteArray) (nextPiece : UInt32 → UInt8 → ByteArray → ByteArray → ByteArray → ByteArray → Walk) : Walk :=
  if IrOpView.byte0 lo == 0 then nextPiece k h piece recs edges asked
  else walkStep p K text pc k h lo piece recs edges asked nextPiece

/-- The general step on an empty slot returns exactly the old high register
    with every flag clear. This holds for either value of the callx flag
    and arbitrary high bytes of the slot, even away from block leaders. -/
private theorem skipEmpty_eq : skipEmpty = walkStep := by
  funext p K text pc k h lo piece recs edges asked nextPiece
  unfold skipEmpty
  split
  · rename_i ht
    have ht := beq_iff_eq.mp ht
    have hp : ∀ g, plain p K text pc (IrOpView.byte0 lo) g = false := by rw [ht]; intro; rfl
    have hb : branches p K text pc lo = false := by unfold branches; dsimp only; rw [ht]; rfl
    have hh : high lo = 0 := by unfold high; dsimp only; rw [ht]; rfl
    have hm : most h 0 = h := by
      unfold most
      exact ite_eq_right (fun hlt => Nat.not_lt_zero h.toNat (UInt8.lt_iff_toNat_lt.mp hlt))
    have hr : rare p K text pc lo h = IrOpView.packHi h.toUInt32 0 := by simp [rare, ht, hh, hm]
    have bits : ∀ r : UInt8, r.toUInt32.toUInt8 = r ∧ r.toUInt32 &&& 256 = 0 ∧ r.toUInt32 &&& 1024 = 0 ∧ r.toUInt32 &&& 2048 = 0 :=
      SlotWord.tag_all (by decide +kernel)
    obtain ⟨back, a, b, c⟩ := bits h
    unfold walkStep
    dsimp only
    rw [hp, hb, hr, IrOpView.word0_packHi, back, a, b, c, ht] <;> rfl
  · rfl

#trjitt_verify_axioms skipEmpty_eq

/-- Over the slots from `pc` on. `k` is the number of the piece, and `h` the highest register it writes so far. -/
def walk (p : PackedIrProg) (K : ByteArray) (text : Bool) : Nat → UInt32 → UInt32 → UInt8 → ByteArray → ByteArray → ByteArray → ByteArray → Walk
  | 0, pc, _, h, piece, recs, edges, asked => ⟨piece, push recs (IrOpView.packHi pc h.toUInt32), edges, asked⟩
  | n + 1, pc, k, h, piece, recs, edges, asked =>
    let piece := put piece pc k
    let lo := SlotWord.lo p pc
    skipEmpty p K text pc k h lo piece recs edges asked
      (fun j r a b c d => walk p K text n (pc + 1) j r a b c d)

/-! ### The proposal -/

/-- Connect piece `k` with that of slot `i`. `n` is the number of slots and `fuel` twice that of pieces. -/
@[inline] def meet (n : UInt32) (fuel : Nat) (piece : ByteArray) (k : UInt32) (up : ByteArray) (i : UInt32) : ByteArray :=
  if i < n then
    let j := get piece i
    if j == k then up else Partition.linkU fuel up k j
  else up

@[noinline] def meets (n : UInt32) (fuel : Nat) (piece : ByteArray) (k : UInt32) (up : ByteArray) (to : List Nat) : ByteArray :=
  to.foldl (fun up i => meet n fuel piece k up i.toUInt32) up

/-- Connect piece `k` with wherever slot `pc` leads. -/
@[noinline] def leap (p : PackedIrProg) (n : UInt32) (fuel : Nat) (piece : ByteArray) (k : UInt32) (up : ByteArray) (pc : UInt32) : ByteArray :=
  meets n fuel piece k up (next pc.toNat (p.getSlot pc.toNat))

/-- Piece `k` writes register `r` too. -/
@[inline] def raise (tops : ByteArray) (k : UInt32) (r : UInt8) : ByteArray := if tops.get! k.toNat < r then tops.set! k.toNat r else tops

/-- The callee of a direct call in slot `pc`, or no slot. -/
@[inline] def called (p : PackedIrProg) (pc : UInt32) : UInt32 :=
  if IrOpView.byte0 (SlotWord.lo p pc) == 15 then IrOpView.word0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) else p.numSlots.toUInt32

/-- What the text at `pc` adds, in piece `k`: where it leads and what it writes. Where a call of the text leaves another return address than the call of its
    slot, the callee of the slot saves all. -/
@[noinline] def textMeet (p : PackedIrProg) (K : ByteArray) (n : UInt32) (fuel : Nat) (piece : ByteArray) (pc k : UInt32) (tops up : ByteArray) : ByteArray × ByteArray :=
  let w := SlotWord.raw p pc
  let kind := kindIn K w
  if kind == 3 then (tops, meet n fuel piece k (meet n fuel piece k up (jump pc (w.toUInt32 >>> 16).toUInt16)) (pc + 1))
  else if kind == 4 then (tops, meet n fuel piece k up (jump pc (w.toUInt32 >>> 16).toUInt16))
  else if kind == 1 || kind == 2 then (tops, meet n fuel piece k up (pc + 1))
  else if kind == 7 && rawSrc w == 1 then
    -- below the text and beyond it are the same, in 32 bits
    let u := pc + 1 + rawImm w
    if u.toNat ≥ p.rawText.size / 8 then (tops, up) else
    let v := called p pc
    (if v < n && (u != v || !p.isLeader u.toNat) then raise tops (get piece v) 10 else tops, meet n fuel piece k up (pc + 1))
  else
    match decodeAtWithMode p.version p.rawText pc.toNat p.version.staticSyscalls with
    | .error _ => (tops, up)
    | .ok insn =>
      let op := IrOpView.ofInsn insn
      let t := touch op
      let tops := if t == 0 then tops else raise tops k (5 + t.toUInt8)
      let v := called p pc
      let differs := v < n && match op with
        | .callImm u => !p.isLeader u.toNat || u != v
        | .callReg _ => true
        | _ => false
      (if differs then raise tops (get piece v) 10 else tops, meets n fuel piece k up (next pc.toNat op))

/-- Connect the pieces at the two ends of the edges from the `i`-th on. -/
def tie (n : UInt32) (fuel : Nat) (piece edges : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, up => up
  | m + 1, i, up =>
    let r := rq edges i
    tie n fuel piece edges m (i + 1) (meet n fuel piece (IrOpView.word1 r) up (IrOpView.word0 r))

/-- Connect the pieces of the slots of `asked`, from the `i`-th on, with those they lead to. -/
def join (p : PackedIrProg) (K : ByteArray) (n : UInt32) (fuel : Nat) (piece asked : ByteArray) : Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, tops, up => (tops, up)
  | m + 1, i, tops, up =>
    let r := rq asked i
    let pc := IrOpView.word0 r
    let k := IrOpView.word1 r &&& 0x7fffffff
    let lo := SlotWord.lo p pc
    let tag := IrOpView.byte0 lo
    let up :=
      if tag - 10 < 5 then meet n fuel piece k up (jump pc (IrOpView.half2 lo))
      else if tag == 28 then meet n fuel piece k (meet n fuel piece k up (jump (pc + 1) (IrOpView.half2 lo))) (pc + 2)
      else if tag == 6 then meet n fuel piece k up (pc + 2)
      else if tag < 28 then up
      else match MacroKind.ofU8 (IrOpView.byte1 lo) with
        | .pubkeyEqBranch => leap p n fuel piece k up pc
        | _ => meet n fuel piece k up (pc + (if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toUInt32))
    if IrOpView.word1 r < 0x80000000 then join p K n fuel piece asked m (i + 1) tops up
    else
      let (tops, up) := textMeet p K n fuel piece pc k tops up
      join p K n fuel piece asked m (i + 1) tops up

/-- Each piece from the `j`-th on points to the first of its class, and that one has the highest register of them all. -/
def settle (recs : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, tops, up => (tops, up)
  | n + 1, j, tops, up =>
    let q := get up j
    let r := get up q
    let up := if r == q then up else put up j r
    let h := (IrOpView.word1 (rq recs j.toNat)).toUInt8
    settle recs n (j + 1) (raise tops r (most h (tops.get! j.toNat))) up

/-! ### Codes, and what is left to check -/

/-- The byte `c` eight times. -/
@[inline] def spread (c : UInt8) : UInt64 := c.toUInt64 * 0x0101010101010101

/-- Eight bytes at a time from `s` on, until `e` is reached. What it writes beyond `e` the next piece writes again. -/
def fill (v : UInt64) (e : UInt32) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, D => D
  | n + 1, s, D => if s < e then fill v e n (s + 8) (FastByteSlab.baWriteU64LE D (SlotWord.off 0 s) v) else D

/-- The codes of the pieces from the `j`-th on, which starts at slot `s`: of each slot (`D`), and of each piece (`cs`). Nothing where a code does not leave room
    for what its piece writes. `e` is the class that the program starts in. -/
def paint (recs tops up : ByteArray) (n e : UInt32) : Nat → Nat → UInt32 → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, _, D, cs => (D, cs)
  | m + 1, j, s, D, cs =>
    let r := rq recs j
    let x := get up j.toUInt32
    let c := (rank (tops.get! x.toNat)).toUInt8 + (if x == e then 8 else 0)
    let t := IrOpView.word0 r
    if s ≤ t && t ≤ n && rank (IrOpView.word1 r).toUInt8 ≤ count c then
      paint recs tops up n e m (j + 1) t (fill (spread c) t ((t - s) >>> 3).toNat.succ s D) (cs.push c)
    else (.empty, .empty)

/-- The edges before the `m`-th lead to slots of the same code. -/
def ties (D cs edges : ByteArray) (n : UInt32) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let r := rq edges m
    let t := IrOpView.word0 r
    if n ≤ t || codeAt D t.toNat == cs.get! (IrOpView.word1 r).toNat then ties D cs edges n m else false

/-- The slots of `asked` before the `m`-th are right. -/
def asks (p : PackedIrProg) (D asked : ByteArray) (text : Bool) (n : UInt32) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let pc := IrOpView.word0 (rq asked m)
    let c := codeAt D pc.toNat
    if slotOk p D text pc.toNat c (codeAt D (pc + 1).toNat == c || n ≤ pc + 1) then asks p D asked text n m else false

/-- Codes for the slots of `p`, or the empty table when they are not right. `callx` says whether the program has a `callx`: then the text counts. -/
@[irreducible] def find (p : PackedIrProg) (callx : Bool) : ByteArray :=
  let n := p.numSlots
  if n == 0 || p.entryPc >= n || n ≥ 2 ^ 31 then .empty else
  let w := n.toUInt32
  let K := opcodeKinds p.version
  let ⟨piece, recs, edges, asked⟩ := walk p K callx n 0 0 0 (ElfReloc.zeroByteArray (4 * n)) (ByteArray.emptyWithCapacity (n + 64)) (ByteArray.emptyWithCapacity (3 * n + 64))
    (ByteArray.emptyWithCapacity (n / 2 + 64))
  let m := recs.size / 8
  let up := tie w (2 * m) piece edges (edges.size / 8) 0 (Partition.singles m 0 (ElfReloc.zeroByteArray (4 * m)))
  let (tops, up) := join p K w (2 * m) piece asked (asked.size / 8) 0 (ElfReloc.zeroByteArray m) up
  let (tops, up) := settle recs m 0 tops up
  let (D, cs) := paint recs tops up w (get up (get piece p.entryPc.toUInt32)) m 0 0 (ElfReloc.zeroByteArray (n + 8)) (ByteArray.emptyWithCapacity (m + 1))
  if D.size == n + 8 && ties D cs edges w (edges.size / 8) && asks p D asked callx w (asked.size / 8) && outer (codeAt D p.entryPc) then D else .empty

/-! ### What the walk says of a slot -/

theorem u8_all {q : UInt8 → Prop} (h : ∀ i : Fin 256, q (UInt8.ofNat i.val)) (t : UInt8) : q t := SlotWord.tag_all h t

theorem rank_mono {a b : UInt8} (h : a ≤ b) : rank a ≤ rank b := by
  have h := UInt8.le_iff_toNat_le.mp h
  unfold rank
  simp only [UInt8.lt_iff_toNat_lt, show (6 : UInt8).toNat = 6 from rfl, show (11 : UInt8).toNat = 11 from rfl]
  repeat' split
  all_goals omega

theorem most_left (a b : UInt8) : a ≤ most a b := by
  unfold most; split
  · rename_i h; exact UInt8.le_of_lt h
  · exact UInt8.le_refl _

theorem most_right (a b : UInt8) : b ≤ most a b := by
  unfold most; split
  · exact UInt8.le_refl _
  · rename_i h; exact UInt8.not_lt.mp h

/-- Slot `pc` is right with every table of codes, if its own code leaves room for `h`, control may run on from it, and the slots `ts` have the same code. -/
def Leads (p : PackedIrProg) (text : Bool) (pc : Nat) (h : UInt8) (ts : List Nat) : Prop :=
  ∀ (D : ByteArray) (c : UInt8), rank h ≤ count c → (∀ t ∈ ts, same p D c t = true) → slotOk p D text pc c true = true

/-- The same where control does not run on. -/
def Stops (p : PackedIrProg) (text : Bool) (pc : Nat) (h : UInt8) (ts : List Nat) : Prop :=
  ∀ (D : ByteArray) (c : UInt8) (on : Bool), rank h ≤ count c → (∀ t ∈ ts, same p D c t = true) → slotOk p D text pc c on = true

theorem goes_tags : ∀ t : UInt8, goes t = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 7 || t == 8 || t == 9 || t == 15 || t == 16 || t == 17 || t == 19 ||
    t == 20 || t == 21 || t == 22 || t == 23 || t == 24 || t == 25 || t == 26 || t == 27) := SlotWord.tag_all (by decide +kernel)

theorem goes_ok {pc : UInt32} {lo hi : UInt64} {h c : UInt8} {f : Nat → Bool} (hg : goes (IrOpView.byte0 lo) = true) (hh : high lo ≤ h)
    (hc : rank h ≤ count c) : (decide (touchW lo hi ≤ count c) && nextW pc.toNat lo hi true f) = true := by
  have hh := Nat.le_trans (rank_mono hh) hc
  unfold high at hh
  rw [goes_tags] at hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  unfold touchW nextW
  rcases hg with ((((((((((((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t <;> rw [t] at hh ⊢ <;>
    (rw [Bool.and_eq_true]; refine ⟨decide_eq_true ?_, rfl⟩) <;> first | exact Nat.zero_le _ | exact hh

theorem ends_ok {pc : Nat} {lo hi : UInt64} {c : UInt8} {on : Bool} {f : Nat → Bool} (h : IrOpView.byte0 lo = 0 ∨ IrOpView.byte0 lo = 18) :
    (decide (touchW lo hi ≤ count c) && nextW pc lo hi on f) = true := by
  unfold touchW nextW
  rcases h with h | h <;> rw [h] <;> rw [Bool.and_eq_true] <;> exact ⟨decide_eq_true (Nat.zero_le _), rfl⟩

theorem kindIn_eq (p : PackedIrProg) (w : UInt64) : kindIn (opcodeKinds p.version) w = rawKind p.version (rawOpc w) := by
  rw [rawKind_eq_lookup]; rfl

theorem sameCall_ok {p : PackedIrProg} {pc : UInt32} {lo w : UInt64} (D : ByteArray) (h : sameCall p pc lo w = true) (ht : ¬ rawCall pc.toNat w < 0) :
    (if p.isLeader (rawCall pc.toNat w).toNat.toUInt32.toNat then
      decide (count (codeAt D (rawCall pc.toNat w).toNat.toUInt32.toNat) ≤ siteW D lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)))
      else siteW D lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) == 5) = true := by
  unfold sameCall at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : (rawCall pc.toNat w).toNat.toUInt32 = pc + 1 + rawImm w := by
    unfold rawCall at ht ⊢
    generalize rawImm w = u at ht ⊢
    have hu := u.toNat_lt
    have hp := pc.toNat_lt
    have hi : (Int32.ofUInt32 u).toInt = if u.toNat < 2147483648 then (u.toNat : Int) else (u.toNat : Int) - 4294967296 := by
      change u.toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_cond]
      change (if 2 * u.toNat < 2 ^ 32 then (u.toNat : Int) else (u.toNat : Int) - ((2 ^ 32 : Nat) : Int)) = _
      split <;> split <;> omega
    rw [hi] at ht ⊢
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
    change _ % 2 ^ 32 = _
    split at ht <;> split <;> omega
  rw [e, ite_eq_left h3]
  refine decide_eq_true ?_
  unfold siteW
  rw [h1, h2]
  exact Nat.le_refl _

theorem calm_ok {p : PackedIrProg} {pc : UInt32} {lo : UInt64} {h c : UInt8} (D : ByteArray)
    (hq : calm p pc lo (SlotWord.raw p pc) (kindIn (opcodeKinds p.version) (SlotWord.raw p pc)) h = true) (hc : rank h ≤ count c) :
    textW p D pc.toNat lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) c true = true := by
  rw [kindIn_eq] at hq
  unfold calm at hq
  rw [SlotWord.raw_eq] at hq
  unfold textW
  split
  · dsimp only
    generalize FastByteSlab.baReadU64LE p.rawText (pc.toNat * 8) = w at hq ⊢
    generalize rawKind p.version (rawOpc w) = k at hq ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rcases hq with ((hq | hq) | ⟨hq, hr⟩) | ⟨hq, hr⟩ <;> subst hq
    · rfl
    · rfl
    · show (decide (rank (rawDst w) ≤ count c) && true) = true
      rw [decide_eq_true (Nat.le_trans (rank_mono hr) hc)]; rfl
    · change (if rawSrc w == 1 then
          if rawCall pc.toNat w < 0 || rawCall pc.toNat w ≥ (p.rawText.size / 8 : Nat) then true else
          true && if p.isLeader (rawCall pc.toNat w).toNat.toUInt32.toNat then
              decide (count (codeAt D (rawCall pc.toNat w).toNat.toUInt32.toNat) ≤ siteW D lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)))
            else siteW D lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) == 5
        else decide (4 ≤ count c) && true) = true
      by_cases hs : rawSrc w = 1
      · rw [ite_eq_left hs] at hr
        rw [ite_eq_left (by rw [hs]; rfl)]
        split
        · rfl
        · rename_i ht
          rw [Bool.true_and]
          refine sameCall_ok D hr fun h0 => ht ?_
          rw [decide_eq_true h0]; rfl
      · rw [ite_eq_right hs] at hr
        rw [ite_eq_right (by rw [beq_iff_eq]; exact hs), Bool.and_true]
        have hr : (9 : UInt8) ≤ h := of_decide_eq_true hr
        exact decide_eq_true (Nat.le_trans (rank_mono hr) hc)
  · rfl

theorem slotOk_intro {p : PackedIrProg} {D : ByteArray} {text : Bool} {pc : UInt32} {c : UInt8} {on : Bool}
    (h1 : ∀ hi, (decide (touchW (SlotWord.lo p pc) hi ≤ count c) && nextW pc.toNat (SlotWord.lo p pc) hi on (same p D c)) = true)
    (h2 : text = true → p.isLeader pc.toNat = false → IrOpView.byte0 (SlotWord.lo p pc) ≠ 0 →
      textW p D pc.toNat (SlotWord.lo p pc) (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) c on = true) : slotOk p D text pc.toNat c on = true := by
  rw [SlotWord.lo_eq] at h1 h2
  unfold slotOk
  split
  · dsimp only
    rw [h1 _, Bool.true_and]
    cases text
    · rfl
    · cases hl : p.isLeader pc.toNat
      · by_cases h0 : IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat)) = 0
        · rw [h0]; rfl
        · rw [h2 rfl hl h0, Bool.or_true]
      · rfl
  · rfl

theorem plain_tags : ∀ t : UInt8, among 0x0fea83be t = true → goes t = true ∧ t ≠ 0 ∧ t ≠ 10 ∧ t ≠ 18 ∧ t ≠ 16 ∧ t ≠ 20 ∧ t ≠ 6 ∧ t < 28 :=
  SlotWord.tag_all (by decide +kernel)

theorem write_tags : ∀ t : UInt8, among 0x022000fe t = (among 0x022000be t || t == 6) := SlotWord.tag_all (by decide +kernel)

theorem plain_ok {p : PackedIrProg} {text : Bool} {pc : UInt32} {h : UInt8}
    (hp : plain p (opcodeKinds p.version) text pc (IrOpView.byte0 (SlotWord.lo p pc))
      (if among 0x022000be (IrOpView.byte0 (SlotWord.lo p pc)) then most h (IrOpView.byte2 (SlotWord.lo p pc)) else h) = true) :
    Leads p text pc.toNat (if among 0x022000be (IrOpView.byte0 (SlotWord.lo p pc)) then most h (IrOpView.byte2 (SlotWord.lo p pc)) else h) [] := by
  intro D c hc _
  unfold plain at hp
  rw [Bool.and_eq_true] at hp
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨g1, g2, _, _, g5, g6, g7, g8⟩ := plain_tags _ h1
  refine slotOk_intro (fun hi => goes_ok g1 ?_ hc) fun ht _ _ => calm_ok D ?_ hc
  · unfold high
    dsimp only
    rw [write_tags, beq_eq_false_iff_ne.mpr g7, Bool.or_false]
    split
    · exact most_right _ _
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact g5), ite_eq_right (by rw [beq_iff_eq]; exact g6)]
      exact UInt8.zero_le
  · subst ht
    unfold calm
    simp only [Bool.not_true, Bool.false_or] at h2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2 <;> simp only [h2, Bool.true_or, Bool.or_true]

theorem pack (h : UInt8) (f : UInt32) (hf : f = 0 ∨ f = 256 ∨ f = 768 ∨ f = 1024 ∨ f = 3072) : (h.toUInt32 ||| f).toUInt8 = h ∧ (h.toUInt32 ||| f) &&& 256 = f &&& 256 ∧
    (h.toUInt32 ||| f) &&& 1024 = f &&& 1024 ∧ (h.toUInt32 ||| f) &&& 2048 = f &&& 2048 := by
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> revert h <;> exact SlotWord.tag_all (by decide +kernel)

theorem byte_back (h : UInt8) : h.toUInt32.toUInt8 = h := SlotWord.tag_all (p := fun h => h.toUInt32.toUInt8 = h) (by decide +kernel) h

theorem goes_not : ∀ t : UInt8, goes t = true → t ≠ 0 ∧ t ≠ 10 ∧ t ≠ 18 := SlotWord.tag_all (by decide +kernel)

theorem rank_most (a b : UInt8) : rank (most a b) = max (rank a) (rank b) := by
  unfold most
  split
  · rename_i h; exact (Nat.max_eq_right (rank_mono (UInt8.le_of_lt h))).symm
  · rename_i h; exact (Nat.max_eq_left (rank_mono (UInt8.not_lt.mp h))).symm

theorem macro_touch : ∀ (lo hi : UInt64), touch (.macroOp (MacroKind.ofU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (IrOpView.byte3 lo &&& 0x0F) (IrOpView.byte3 lo >>> 4)
    (IrOpView.half2 lo).toUInt8 (IrOpView.half2 lo >>> 8).toUInt8 (IrOpView.half3 lo).toUInt8 (IrOpView.half3 lo >>> 8).toUInt8 (IrOpView.word0 hi) (IrOpView.word1 hi)) =
    rank (highM lo) := fun lo hi => by
  unfold highM
  dsimp only
  generalize (IrOpView.half2 lo).toUInt8 = r0
  generalize (IrOpView.half2 lo >>> 8).toUInt8 = r1
  generalize (IrOpView.half3 lo).toUInt8 = r2
  generalize IrOpView.byte1 lo = k
  have key : ∀ k : UInt8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      (MacroKind.ofU8 k = .winStorePair64 ∧ ¬ k < 16 ∧ (k == 17) = false) := SlotWord.tag_all (by decide +kernel)
  rcases key k with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨h1, h2, h3⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => rw [h1, ite_eq_right h2, h3]; rfl
  all_goals subst h
  all_goals first | rfl | exact (rank_most _ _).symm

theorem tag_big : ∀ t : UInt8, ¬ t < 29 → t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 9 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 16 ∧ t ≠ 17 ∧
    t ≠ 18 ∧ t ≠ 19 ∧ t ≠ 20 ∧ t ≠ 21 ∧ t ≠ 22 ∧ t ≠ 23 ∧ t ≠ 24 ∧ t ≠ 25 ∧ t ≠ 26 ∧ t ≠ 27 ∧ t ≠ 28 ∧ ¬ t < 28 ∧ among 0x022000fe t = false := SlotWord.tag_all (by decide +kernel)

theorem decode_macro {lo : UInt64} (hi : UInt64) (h : ¬ IrOpView.byte0 lo < 29) : IrOpView.decodeSlot lo hi =
    .macroOp (MacroKind.ofU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (IrOpView.byte3 lo &&& 0x0F) (IrOpView.byte3 lo >>> 4)
    (IrOpView.half2 lo).toUInt8 (IrOpView.half2 lo >>> 8).toUInt8 (IrOpView.half3 lo).toUInt8 (IrOpView.half3 lo >>> 8).toUInt8 (IrOpView.word0 hi) (IrOpView.word1 hi) := by
  have g := tag_big _ h
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t at g
  split <;> first | rfl | (exfalso; simp at g)

theorem macro_next (pc : Nat) (lo hi : UInt64) (h : ¬ IrOpView.byte0 lo < 29) (hk : IrOpView.byte1 lo ≠ 16) :
    next pc (IrOpView.decodeSlot lo hi) = [pc + (if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat)] := by
  rw [decode_macro hi h]
  have key : ∀ k : UInt8, k ≠ 16 → MacroKind.ofU8 k ≠ .pubkeyEqBranch := SlotWord.tag_all (by decide +kernel)
  have hk := key _ hk
  have hs : (if (IrOpView.byte2 lo).toNat == 0 then 1 else (IrOpView.byte2 lo).toNat) = (if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat) := by
    congr 1
  rw [← hs]
  generalize MacroKind.ofU8 (IrOpView.byte1 lo) = k at hk
  cases k <;> first | rfl | exact absurd rfl hk

theorem nextW_any {lo hi : UInt64} {on : Bool} {f : Nat → Bool} (pc : Nat) (h : ¬ IrOpView.byte0 lo < 29) :
    nextW pc lo hi on f = (next pc (IrOpView.decodeSlot lo hi)).all f := by
  have g := tag_big _ h
  unfold nextW
  split <;> first | rfl | (rename_i e; exact absurd (by rw [e]; decide) h)

theorem branch_tags : ∀ t : UInt8, (t - 10 < 5) → t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 := SlotWord.tag_all (by decide +kernel)

theorem branch_ok {p : PackedIrProg} {text : Bool} {pc : UInt32} (hp : pc.toNat < 2 ^ 31) (h : branches p (opcodeKinds p.version) text pc (SlotWord.lo p pc) = true) (r : UInt8) :
    (IrOpView.byte0 (SlotWord.lo p pc) = 10 ∧ Stops p text pc.toNat r [(jump pc (IrOpView.half2 (SlotWord.lo p pc))).toNat]) ∨
    (IrOpView.byte0 (SlotWord.lo p pc) ≠ 10 ∧ IrOpView.byte0 (SlotWord.lo p pc) ≠ 18 ∧ Leads p text pc.toNat r [(jump pc (IrOpView.half2 (SlotWord.lo p pc))).toNat]) := by
  unfold branches at h
  dsimp only at h
  rw [kindIn_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h4⟩ := h
  have ht := branch_tags _ h1
  have main : ∀ (D : ByteArray) (c : UInt8) (on : Bool), (IrOpView.byte0 (SlotWord.lo p pc) = 10 ∨ on = true) →
      (∀ t ∈ [(jump pc (IrOpView.half2 (SlotWord.lo p pc))).toNat], same p D c t = true) → slotOk p D text pc.toNat c on = true := fun D c on h3 h2 => by
    have h2 := h2 _ (List.mem_singleton.mpr rfl)
    rw [SlotWord.jump_eq hp] at h2
    refine slotOk_intro (fun hi => ?_) fun t1 t2 _ => ?_
    · unfold touchW nextW
      rcases ht with t | t | t | t | t
      · rw [t, Bool.and_eq_true]; exact ⟨decide_eq_true (Nat.zero_le _), h2⟩
      all_goals
        have h3 : on = true := h3.resolve_left (by rw [t]; decide)
        rw [t, Bool.and_eq_true]
        refine ⟨decide_eq_true (Nat.zero_le _), ?_⟩
        show (same p D c _ && on) = true
        rw [h3, h2]; rfl
    · rw [t1, t2] at h4
      simp only [Bool.not_true, Bool.false_or, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨h4, h5⟩ := h4
      unfold textW
      rw [SlotWord.raw_eq] at h4 h5
      split
      · dsimp only
        generalize FastByteSlab.baReadU64LE p.rawText (pc.toNat * 8) = w at h4 h5 ⊢
        rw [← h5] at h2
        by_cases t : IrOpView.byte0 (SlotWord.lo p pc) = 10
        · rw [ite_eq_left t] at h4
          rw [h4]; exact h2
        · rw [ite_eq_right t] at h4
          have h3 : on = true := h3.resolve_left t
          rw [h4]; show (same p D c (jumpTargetPc pc.toNat (rawOff w)) && on) = true
          rw [h3, Bool.and_true]; exact h2
      · rfl
  by_cases t : IrOpView.byte0 (SlotWord.lo p pc) = 10
  · exact .inl ⟨t, fun D c on _ h2 => main D c on (.inl t) h2⟩
  · refine .inr ⟨t, ?_, fun D c _ h2 => main D c true (.inr rfl) h2⟩
    rcases ht with e | e | e | e | e <;> rw [e] <;> decide

theorem high_macro {lo : UInt64} (h : ¬ IrOpView.byte0 lo < 29) : high lo = highM lo := by
  unfold high
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, g28, g29, g30⟩ := tag_big _ h
  dsimp only
  rw [g30, ite_eq_right Bool.false_ne_true, ite_eq_right g29, ite_eq_right (by rw [beq_iff_eq]; exact g28)]

theorem strides_tags {lo : UInt64} (h : strides lo = true) : IrOpView.byte0 lo = 6 ∨ (¬ IrOpView.byte0 lo < 29 ∧ IrOpView.byte1 lo ≠ 16) := by
  unfold strides at h
  dsimp only at h
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  exact h.imp id fun h => ⟨UInt8.not_lt.mpr h.1, h.2⟩

theorem behind_eq {pc : UInt32} (hp : pc.toNat < 2 ^ 31) (lo : UInt64) : (behind pc lo).toNat =
    pc.toNat + (if IrOpView.byte0 lo == 6 then 2 else if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toNat) := by
  have b := (IrOpView.byte2 lo).toNat_lt
  unfold behind
  split
  · rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 2 < _; omega)
  · split
    · rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
    · rw [UInt32.toNat_add, UInt8.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)

/-- The operation itself, of one that takes several slots. -/
theorem stride_ok {p : PackedIrProg} {D : ByteArray} {pc : UInt32} {lo hi : UInt64} {h c : UInt8} {on : Bool} (hp : pc.toNat < 2 ^ 31) (hs : strides lo = true) (hh : high lo ≤ h)
    (hc : rank h ≤ count c) (ht : same p D c (behind pc lo).toNat = true) : (decide (touchW lo hi ≤ count c) && nextW pc.toNat lo hi on (same p D c)) = true := by
  have hh := Nat.le_trans (rank_mono hh) hc
  rw [behind_eq hp] at ht
  rw [Bool.and_eq_true]
  rcases strides_tags hs with t | ⟨b, hk⟩
  · unfold high at hh
    unfold touchW nextW
    rw [t] at hh ht ⊢
    exact ⟨decide_eq_true hh, ht⟩
  · rw [high_macro b] at hh
    have b6 : (IrOpView.byte0 lo == 6) = false := beq_eq_false_iff_ne.mpr fun e => b (by rw [e]; decide)
    rw [b6, ite_eq_right Bool.false_ne_true] at ht
    refine ⟨decide_eq_true ?_, ?_⟩
    · rw [touchW_eq, decode_macro hi b, macro_touch]; exact hh
    · rw [nextW_any pc.toNat b, macro_next _ _ _ b hk]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact ht

/-- And of a comparison with its branch. -/
theorem fused_ok {p : PackedIrProg} {D : ByteArray} {pc : UInt32} {lo hi : UInt64} {h c : UInt8} {on : Bool} (hp : pc.toNat + 1 < 2 ^ 31) (t : IrOpView.byte0 lo = 28) (hh : high lo ≤ h)
    (hc : rank h ≤ count c) (h1 : same p D c (jump (pc + 1) (IrOpView.half2 lo)).toNat = true) (h2 : same p D c (pc + 2).toNat = true) :
    (decide (touchW lo hi ≤ count c) && nextW pc.toNat lo hi on (same p D c)) = true := by
  have hh := Nat.le_trans (rank_mono hh) hc
  have p2 : (pc + 2).toNat = pc.toNat + 2 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 2 < _; omega)
  have p1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
  rw [SlotWord.jump_eq (by omega), p1] at h1
  rw [p2] at h2
  unfold high at hh
  unfold touchW nextW
  rw [t] at hh ⊢
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hh, ?_⟩
  show (same p D c _ && same p D c (pc.toNat + 2)) = true
  rw [h1, h2]; rfl

/-- The text of a slot that skips the next one, as an `lddw` does. -/
theorem skips_ok {p : PackedIrProg} {pc : UInt32} {lo hi : UInt64} {h c : UInt8} {D : ByteArray} {on : Bool} (hk : kindIn (opcodeKinds p.version) (SlotWord.raw p pc) = 6)
    (hd : rawDst (SlotWord.raw p pc) ≤ h) (hc : rank h ≤ count c) (h2 : same p D c (pc.toNat + 2) = true) : textW p D pc.toNat lo hi c on = true := by
  rw [kindIn_eq] at hk
  rw [SlotWord.raw_eq] at hk hd
  unfold textW
  split
  · dsimp only
    rw [hk]
    generalize FastByteSlab.baReadU64LE p.rawText (pc.toNat * 8) = w at hd
    show (if (pc.toNat + 1) * 8 + 8 ≤ p.rawText.size then rawOpc (FastByteSlab.baReadU64LE p.rawText ((pc.toNat + 1) * 8)) != 0 ||
      decide (rank (rawDst w) ≤ count c) && same p D c (pc.toNat + 2) else true) = true
    rw [decide_eq_true (Nat.le_trans (rank_mono hd) hc), h2]
    simp
  · rfl

/-- What the walk writes down of a slot in `r`, in piece-independent terms. -/
def Says (p : PackedIrProg) (text : Bool) (pc : UInt32) (h : UInt8) (r : UInt64) : Prop :=
  h ≤ (IrOpView.word0 r).toUInt8 ∧ (IrOpView.word0 r &&& 256 = 0 →
    ∃ ts : List Nat, (∀ t ∈ ts, (IrOpView.word0 r &&& 1024 ≠ 0 ∧ t = (IrOpView.word1 r).toNat) ∨ (IrOpView.word0 r &&& 2048 ≠ 0 ∧ t = (pc + 2).toNat)) ∧
      (Stops p text pc.toNat (IrOpView.word0 r).toUInt8 ts ∨
        (Leads p text pc.toNat (IrOpView.word0 r).toUInt8 ts ∧ IrOpView.byte0 (SlotWord.lo p pc) ≠ 10 ∧ IrOpView.byte0 (SlotWord.lo p pc) ≠ 18)))

theorem says_asked {p : PackedIrProg} {text : Bool} {pc : UInt32} {h g : UInt8} (hl : h ≤ g) (f : UInt32) (hf : f = 256 ∨ f = 768) : Says p text pc h (IrOpView.packHi (g.toUInt32 ||| f) 0) := by
  obtain ⟨a, b, _, _⟩ := pack g f (by rcases hf with h | h <;> simp [h])
  unfold Says
  rw [IrOpView.word0_packHi, a, b]
  refine ⟨hl, fun h0 => ?_⟩
  rcases hf with h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)

/-- **A slot that is not to be asked is right, if its edges are.** -/
theorem rare_ok (p : PackedIrProg) (text : Bool) (pc : UInt32) (hp : pc.toNat + 1 < 2 ^ 31) (h : UInt8) : Says p text pc h (rare p (opcodeKinds p.version) text pc (SlotWord.lo p pc) h) := by
  unfold rare
  dsimp only
  generalize hg : most h (high (SlotWord.lo p pc)) = g
  have hl : h ≤ g := by rw [← hg]; exact most_left _ _
  have hr : high (SlotWord.lo p pc) ≤ g := by rw [← hg]; exact most_right _ _
  generalize hq : (!text || IrOpView.byte0 (SlotWord.lo p pc) == 0 || p.isLeader pc.toNat) = quiet
  have notext : quiet = true → text = true → p.isLeader pc.toNat = false → IrOpView.byte0 (SlotWord.lo p pc) ≠ 0 → False := fun h0 h1 h2 h3 => by
    rw [h1, h2, beq_eq_false_iff_ne.mpr h3] at hq; rw [← hq] at h0; exact absurd h0 (by decide)
  generalize hg2 : (if quiet = true then g else if (kindIn (opcodeKinds p.version) (SlotWord.raw p pc) == 1 || kindIn (opcodeKinds p.version) (SlotWord.raw p pc) == 6) = true then
      most g (rawDst (SlotWord.raw p pc))
    else if (kindIn (opcodeKinds p.version) (SlotWord.raw p pc) == 7 && rawSrc (SlotWord.raw p pc) != 1) = true then most g 9 else g) = g2
  have hl2 : g ≤ g2 := by
    rw [← hg2]
    cases quiet
    · rw [ite_eq_right Bool.false_ne_true]
      split
      · exact most_left _ _
      · split
        · exact most_left _ _
        · exact UInt8.le_refl _
    · exact UInt8.le_refl _
  have hd : quiet = false → kindIn (opcodeKinds p.version) (SlotWord.raw p pc) = 6 → rawDst (SlotWord.raw p pc) ≤ g2 := fun e k => by
    rw [← hg2, e, ite_eq_right Bool.false_ne_true, k]; exact most_right _ _
  have hh := UInt8.le_trans hr hl2
  have hl := UInt8.le_trans hl hl2
  have some_f : ∀ b : Bool, ((if b then 768 else 256 : UInt32) = 256 ∨ (if b then 768 else 256 : UInt32) = 768) := fun b => by cases b <;> simp
  have none_f : ∀ (P : Prop), (∃ ts : List Nat, (∀ t ∈ ts, P) ∧ ts = []) := fun _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
  split
  · rename_i he
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at he
    split
    · rename_i hz
      unfold Says
      rw [IrOpView.word0_packHi, byte_back]
      refine ⟨hl, fun _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, .inl fun D c on _ _ => slotOk_intro (fun _ => ends_ok he) fun a b d => ?_⟩⟩
      rw [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with hz | hz
      · exact (notext hz a b d).elim
      · rw [kindIn_eq, SlotWord.raw_eq] at hz
        unfold textW
        split
        · dsimp only; rw [hz]; rfl
        · rfl
    · exact says_asked hl _ (some_f _)
  rename_i he
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, not_or] at he
  split
  · rename_i hz
    -- the text, when the slot behind the next has the same code if the text skips one
    have tx : ∀ (D : ByteArray) (c : UInt8), rank g2 ≤ count c → (IrOpView.byte0 (SlotWord.lo p pc) = 6 → same p D c (pc.toNat + 2) = true) →
        text = true → p.isLeader pc.toNat = false → IrOpView.byte0 (SlotWord.lo p pc) ≠ 0 →
        textW p D pc.toNat (SlotWord.lo p pc) (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) c true = true := fun D c hc h2 a b d => by
      have hqf : quiet = false := by cases hqq : quiet; rfl; exact (notext hqq a b d).elim
      rw [hqf, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hz
      rcases hz with hz | ⟨h6, k6⟩
      · exact calm_ok D hz hc
      · exact skips_ok k6 (hd hqf k6) hc (h2 h6)
    split
    · rename_i hgo
      unfold Says
      rw [IrOpView.word0_packHi, byte_back]
      exact ⟨hl, fun _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, .inr ⟨fun D c hc _ => slotOk_intro (fun _ => goes_ok hgo hh hc)
        (tx D c hc fun h6 => by rw [h6] at hgo; exact absurd hgo (by decide)), (goes_not _ hgo).2⟩⟩⟩
    split
    · rename_i hst
      obtain ⟨a, b, d, _⟩ := pack g2 1024 (by simp)
      unfold Says
      rw [IrOpView.word0_packHi, IrOpView.word1_packHi, a, b, d]
      refine ⟨hl, fun _ => ⟨[(behind pc (SlotWord.lo p pc)).toNat], fun t ht => .inl ⟨by decide, List.mem_singleton.mp ht⟩, .inr ⟨fun D c hc hts => ?_, ?_⟩⟩⟩
      · have hts := hts _ (List.mem_singleton.mpr rfl)
        refine slotOk_intro (fun _ => stride_ok (by omega) hst hh hc hts) (tx D c hc fun h6 => ?_)
        rw [behind_eq (by omega), h6] at hts; exact hts
      · rcases strides_tags hst with t | ⟨t, _⟩
        · rw [t]; decide
        · exact ⟨fun e => t (by rw [e]; decide), fun e => t (by rw [e]; decide)⟩
    split
    · rename_i h28
      rw [beq_iff_eq] at h28
      obtain ⟨a, b, d, e⟩ := pack g2 3072 (by simp)
      unfold Says
      rw [IrOpView.word0_packHi, IrOpView.word1_packHi, a, b, d, e]
      refine ⟨hl, fun _ => ⟨[(jump (pc + 1) (IrOpView.half2 (SlotWord.lo p pc))).toNat, (pc + 2).toNat], fun t ht => ?_, .inr ⟨fun D c hc hts => ?_, by rw [h28]; decide⟩⟩⟩
      · rcases List.mem_cons.mp ht with ht | ht
        · exact .inl ⟨by decide, ht⟩
        · exact .inr ⟨by decide, List.mem_singleton.mp ht⟩
      · exact slotOk_intro (fun _ => fused_ok hp h28 hh hc (hts _ (List.mem_cons_self ..)) (hts _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
          (tx D c hc fun h6 => by rw [h28] at h6; exact absurd h6 (by decide))
    · exact says_asked hl _ (some_f _)
  · exact says_asked hl _ (some_f _)

theorem Stops.mono {p : PackedIrProg} {text : Bool} {pc : Nat} {a b : UInt8} {ts : List Nat} (h : a ≤ b) (H : Stops p text pc a ts) : Stops p text pc b ts :=
  fun D c on hc => H D c on (Nat.le_trans (rank_mono h) hc)

theorem Leads.mono {p : PackedIrProg} {text : Bool} {pc : Nat} {a b : UInt8} {ts : List Nat} (h : a ≤ b) (H : Leads p text pc a ts) : Leads p text pc b ts :=
  fun D c hc => H D c (Nat.le_trans (rank_mono h) hc)

/-! ### What the walk leaves -/

/-- Piece `j` ends in front of this slot. -/
def stopOf (recs : ByteArray) (j : Nat) : Nat := (IrOpView.word0 (rq recs j)).toNat
/-- And it starts here. -/
def startOf (recs : ByteArray) : Nat → Nat
  | 0 => 0
  | j + 1 => stopOf recs j
/-- The highest register it writes. -/
def topOf (recs : ByteArray) (j : Nat) : UInt8 := (IrOpView.word1 (rq recs j)).toUInt8

def Asked (asked : ByteArray) (q : Nat) : Prop := ∃ a, 8 * a + 8 ≤ asked.size ∧ (IrOpView.word0 (rq asked a)).toNat = q

/-- There is an edge from piece `j` to slot `t`. -/
def Edge (edges : ByteArray) (j t : Nat) : Prop := ∃ a, 8 * a + 8 ≤ edges.size ∧ (IrOpView.word0 (rq edges a)).toNat = t ∧ (IrOpView.word1 (rq edges a)).toNat = j

/-- Slot `q` lies in piece `j`, and is right if the code of that piece is, also at the other ends of its edges. -/
def InPiece (p : PackedIrProg) (text : Bool) (recs edges : ByteArray) (q j : Nat) : Prop :=
  startOf recs j ≤ q ∧ q < stopOf recs j ∧ ∃ ts, (∀ t ∈ ts, Edge edges j t) ∧
    (Stops p text q (topOf recs j) ts ∨ (Leads p text q (topOf recs j) ts ∧ (q + 1 < stopOf recs j ∨ q + 1 = p.numSlots)))

def Told (p : PackedIrProg) (text : Bool) (recs edges asked : ByteArray) (q : Nat) : Prop :=
  Asked asked q ∨ ∃ j, 8 * j + 8 ≤ recs.size ∧ InPiece p text recs edges q j

/-- Slot `q` lies in the open piece `m`, which writes up to `h`. -/
def Open (p : PackedIrProg) (text : Bool) (recs edges : ByteArray) (h : UInt8) (m q : Nat) : Prop :=
  startOf recs m ≤ q ∧ ∃ ts, (∀ t ∈ ts, Edge edges m t) ∧ (Stops p text q h ts ∨ Leads p text q h ts)

/-- In front of slot `pc`. -/
structure WalkInv (p : PackedIrProg) (text : Bool) (recs edges asked : ByteArray) (pc : Nat) (h : UInt8) (m : Nat) : Prop where
  recs_size : recs.size = 8 * m
  edges_size : edges.size % 8 = 0
  asked_size : asked.size % 8 = 0
  start_le : startOf recs m ≤ pc
  told : ∀ q, q < pc → Told p text recs edges asked q ∨ Open p text recs edges h m q

theorem Asked.grow {asked : ByteArray} {q : Nat} (v : UInt64) (h : Asked asked q) : Asked (push asked v) q := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [FlatSlab.push_size]; omega, by rw [FlatSlab.rq_push h1]; exact h2⟩

theorem Asked.last {asked : ByteArray} (hs : asked.size % 8 = 0) (pc x : UInt32) : Asked (push asked (IrOpView.packHi pc x)) pc.toNat :=
  ⟨asked.size / 8, by rw [FlatSlab.push_size]; omega, by rw [FlatSlab.rq_push_self (by omega), IrOpView.word0_packHi]⟩

theorem Edge.grow {edges : ByteArray} {j t : Nat} (v : UInt64) (h : Edge edges j t) : Edge (push edges v) j t := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [FlatSlab.push_size]; omega, by rw [FlatSlab.rq_push h1]; exact h2⟩

theorem Edge.last {edges : ByteArray} (hs : edges.size % 8 = 0) (t k : UInt32) : Edge (push edges (IrOpView.packHi t k)) k.toNat t.toNat :=
  ⟨edges.size / 8, by rw [FlatSlab.push_size]; omega, by rw [FlatSlab.rq_push_self (by omega), IrOpView.word0_packHi, IrOpView.word1_packHi]; exact ⟨rfl, rfl⟩⟩

theorem startOf_push {recs : ByteArray} {m j : Nat} (hs : recs.size = 8 * m) (v : UInt64) (hj : j ≤ m) : startOf (push recs v) j = startOf recs j := by
  cases j with
  | zero => rfl
  | succ j => show stopOf _ j = stopOf _ j; unfold stopOf; rw [FlatSlab.rq_push (by omega)]

theorem InPiece.grow {p : PackedIrProg} {text : Bool} {recs edges : ByteArray} {q j m : Nat} (hs : recs.size = 8 * m) (v : UInt64) (hj : j < m) (h : InPiece p text recs edges q j) :
    InPiece p text (push recs v) edges q j := by
  have e : rq (FlatSlab.push recs v) j = rq recs j := FlatSlab.rq_push (by omega) v
  unfold InPiece topOf stopOf at *
  rw [startOf_push hs v (Nat.le_of_lt hj), e]; exact h

/-- More edges and more slots to ask, and a higher register: what was told stays true. -/
theorem Told.more {p : PackedIrProg} {text : Bool} {recs edges asked edges' asked' : ByteArray} {q : Nat} (he : ∀ j t, Edge edges j t → Edge edges' j t) (ha : Asked asked q → Asked asked' q)
    (h : Told p text recs edges asked q) : Told p text recs edges' asked' q :=
  h.imp ha fun ⟨j, h1, h2, h3, ts, h4, h5⟩ => ⟨j, h1, h2, h3, ts, fun t ht => he j t (h4 t ht), h5⟩

theorem Open.more {p : PackedIrProg} {text : Bool} {recs edges edges' : ByteArray} {a b : UInt8} {m q : Nat} (he : ∀ j t, Edge edges j t → Edge edges' j t) (hab : a ≤ b)
    (h : Open p text recs edges a m q) : Open p text recs edges' b m q :=
  have ⟨h1, ts, h2, h3⟩ := h
  ⟨h1, ts, fun t ht => he m t (h2 t ht), h3.imp (·.mono hab) (·.mono hab)⟩

/-- One slot more. -/
theorem WalkInv.next {p : PackedIrProg} {text : Bool} {recs edges asked edges' asked' : ByteArray} {pc : Nat} {a b : UInt8} {m : Nat} (I : WalkInv p text recs edges asked pc a m)
    (he : ∀ j t, Edge edges j t → Edge edges' j t) (ha : ∀ q, Asked asked q → Asked asked' q) (hab : a ≤ b) (es : edges'.size % 8 = 0) (as : asked'.size % 8 = 0)
    (own : Told p text recs edges' asked' pc ∨ Open p text recs edges' b m pc) : WalkInv p text recs edges' asked' (pc + 1) b m := by
  refine ⟨I.recs_size, es, as, by have := I.start_le; omega, fun q hq => ?_⟩
  by_cases e : q = pc
  · subst e; exact own
  · exact (I.told q (by omega)).imp (·.more he (ha q)) (·.more he hab)

/-- The open piece ends in front of `stop`. -/
theorem WalkInv.close {p : PackedIrProg} {text : Bool} {recs edges asked : ByteArray} {h : UInt8} {m : Nat} {stop : UInt32} (I : WalkInv p text recs edges asked stop.toNat h m)
    (hlast : ∀ q, q + 1 = stop.toNat → stop.toNat = p.numSlots ∨ Told p text recs edges asked q ∨ ∃ ts, (∀ t ∈ ts, Edge edges m t) ∧ Stops p text q h ts) :
    ∀ q, q < stop.toNat → Told p text (push recs (IrOpView.packHi stop h.toUInt32)) edges asked q := by
  intro q hq
  have old : Told p text recs edges asked q → Told p text (push recs (IrOpView.packHi stop h.toUInt32)) edges asked q := fun t => by
    rcases t with t | ⟨j, h1, h2⟩
    · exact .inl t
    · have := I.recs_size
      exact .inr ⟨j, by rw [FlatSlab.push_size]; omega, h2.grow I.recs_size _ (by omega)⟩
  have new : startOf recs m ≤ q → (∃ ts, (∀ t ∈ ts, Edge edges m t) ∧ (Stops p text q h ts ∨ (Leads p text q h ts ∧ (q + 1 < stop.toNat ∨ q + 1 = p.numSlots)))) →
      Told p text (push recs (IrOpView.packHi stop h.toUInt32)) edges asked q := fun h1 h2 => by
    refine .inr ⟨m, by rw [FlatSlab.push_size, I.recs_size]; omega, ?_⟩
    unfold InPiece topOf stopOf
    rw [startOf_push I.recs_size _ (Nat.le_refl _), FlatSlab.rq_push_self I.recs_size, IrOpView.word0_packHi, IrOpView.word1_packHi, byte_back]
    exact ⟨h1, hq, h2⟩
  rcases I.told q hq with t | ⟨h1, ts, h2, h3⟩
  · exact old t
  · rcases h3 with h3 | h3
    · exact new h1 ⟨ts, h2, .inl h3⟩
    · by_cases e : q + 1 = stop.toNat
      · rcases hlast q e with a | a | ⟨us, a, b⟩
        · exact new h1 ⟨ts, h2, .inr ⟨h3, .inr (by omega)⟩⟩
        · exact old a
        · exact new h1 ⟨us, a, .inl b⟩
      · exact new h1 ⟨ts, h2, .inr ⟨h3, .inl (by omega)⟩⟩

theorem WalkInv.start {p : PackedIrProg} {text : Bool} {recs edges asked : ByteArray} {h : UInt8} {m : Nat} {stop : UInt32} (I : WalkInv p text recs edges asked stop.toNat h m)
    (T : ∀ q, q < stop.toNat → Told p text (push recs (IrOpView.packHi stop h.toUInt32)) edges asked q) :
    WalkInv p text (push recs (IrOpView.packHi stop h.toUInt32)) edges asked stop.toNat 0 (m + 1) := by
  refine ⟨by rw [FlatSlab.push_size, I.recs_size]; omega, I.edges_size, I.asked_size, ?_, fun q hq => .inl (T q hq)⟩
  show stopOf _ m ≤ _
  unfold stopOf
  rw [FlatSlab.rq_push_self I.recs_size, IrOpView.word0_packHi]
  exact Nat.le_refl _

/-- **Every slot is told of.** -/
theorem walk_spec (p : PackedIrProg) (text : Bool) (hN : p.numSlots < 2 ^ 31) : ∀ (n : Nat) (pc k : UInt32) (h : UInt8) (piece recs edges asked : ByteArray) (m : Nat),
    pc.toNat + n = p.numSlots → k.toNat = m → m ≤ pc.toNat → WalkInv p text recs edges asked pc.toNat h m →
    let w := walk p (opcodeKinds p.version) text n pc k h piece recs edges asked
    w.recs.size % 8 = 0 ∧ w.edges.size % 8 = 0 ∧ w.asked.size % 8 = 0 ∧ ∀ q, q < p.numSlots → Told p text w.recs w.edges w.asked q
  | 0, pc, k, h, piece, recs, edges, asked, m, hn, _, _, I => by
    refine ⟨?_, I.edges_size, I.asked_size, ?_⟩
    · show (push recs _).size % 8 = 0
      rw [FlatSlab.push_size, I.recs_size]; omega
    · have hn : pc.toNat = p.numSlots := hn
      rw [← hn]
      exact I.close fun q _ => .inl hn
  | n + 1, pc, k, h, piece, recs, edges, asked, m, hn, hk, hm, I => by
    have pc1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
    have k1 : (k + 1).toNat = m + 1 := by rw [UInt32.toNat_add, hk]; exact Nat.mod_eq_of_lt (by change m + 1 < _; omega)
    unfold walk
    rw [skipEmpty_eq]
    unfold walkStep
    dsimp only
    by_cases hp : plain p (opcodeKinds p.version) text pc (IrOpView.byte0 (SlotWord.lo p pc))
      (if among 0x022000be (IrOpView.byte0 (SlotWord.lo p pc)) = true then most h (IrOpView.byte2 (SlotWord.lo p pc)) else h) = true
    · rw [ite_eq_left hp]
      have hq := plain_ok hp
      refine walk_spec p text hN n (pc + 1) k _ _ recs edges asked m (by omega) hk (by omega) ?_
      rw [pc1]
      refine I.next (fun _ _ => id) (fun _ => id) ?_ I.edges_size I.asked_size (.inr ⟨I.start_le, [], fun _ h => (List.not_mem_nil h).elim, .inr hq⟩)
      split
      · exact most_left _ _
      · exact UInt8.le_refl _
    rw [ite_eq_right hp]
    by_cases hb : branches p (opcodeKinds p.version) text pc (SlotWord.lo p pc) = true
    · rw [ite_eq_left hb]
      have hq := branch_ok (by omega) hb h
      generalize hE : push edges (IrOpView.packHi (jump pc (IrOpView.half2 (SlotWord.lo p pc))) k) = E
      have el : Edge E m (jump pc (IrOpView.half2 (SlotWord.lo p pc))).toNat := by rw [← hE, ← hk]; exact Edge.last I.edges_size _ _
      have eg : ∀ j t, Edge edges j t → Edge E j t := fun j t e => by rw [← hE]; exact e.grow _
      have es : E.size % 8 = 0 := by have := I.edges_size; rw [← hE, FlatSlab.push_size]; omega
      have et : ∀ t ∈ [(jump pc (IrOpView.half2 (SlotWord.lo p pc))).toNat], Edge E m t := fun t ht => by rw [List.mem_singleton.mp ht]; exact el
      rcases hq with ⟨t, hq⟩ | ⟨t, _, hq⟩
      · rw [ite_eq_left (beq_iff_eq.mpr t)]
        have J : WalkInv p text recs E asked (pc + 1).toNat h m := by
          rw [pc1]; exact I.next eg (fun _ => id) (UInt8.le_refl _) es I.asked_size (.inr ⟨I.start_le, _, et, .inl hq⟩)
        exact walk_spec p text hN n (pc + 1) (k + 1) 0 _ _ _ _ (m + 1) (by omega) k1 (by omega) (J.start (J.close fun q hq' => by
          have : q = pc.toNat := by omega
          subst this; exact .inr (.inr ⟨_, et, hq⟩)))
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact t)]
        refine walk_spec p text hN n (pc + 1) k h _ _ _ _ m (by omega) hk (by omega) ?_
        rw [pc1]; exact I.next eg (fun _ => id) (UInt8.le_refl _) es I.asked_size (.inr ⟨I.start_le, _, et, .inr hq⟩)
    rw [ite_eq_right hb]
    obtain ⟨r1, r2⟩ := rare_ok p text pc (by omega) h
    generalize rare p (opcodeKinds p.version) text pc (SlotWord.lo p pc) h = r at r1 r2 ⊢
    generalize hE : (if (IrOpView.word0 r &&& 1024 != 0) = true then push edges (IrOpView.packHi (IrOpView.word1 r) k) else edges) = E
    generalize hF : (if (IrOpView.word0 r &&& 2048 != 0) = true then push E (IrOpView.packHi (pc + 2) k) else E) = F
    generalize hA : (if (IrOpView.word0 r &&& 256 != 0) = true then push asked (IrOpView.packHi pc (k ||| IrOpView.word0 r >>> 9 <<< 31)) else asked) = A
    have es : E.size % 8 = 0 := by
      have := I.edges_size
      rw [← hE]; split
      · rw [FlatSlab.push_size]; omega
      · exact this
    have fs : F.size % 8 = 0 := by
      rw [← hF]; split
      · rw [FlatSlab.push_size]; omega
      · exact es
    have as : A.size % 8 = 0 := by
      have := I.asked_size
      rw [← hA]; split
      · rw [FlatSlab.push_size]; omega
      · exact this
    have ge : ∀ j t, Edge edges j t → Edge E j t := fun j t e => by
      rw [← hE]; split
      · exact e.grow _
      · exact e
    have gf : ∀ j t, Edge E j t → Edge F j t := fun j t e => by
      rw [← hF]; split
      · exact e.grow _
      · exact e
    have ga : ∀ q, Asked asked q → Asked A q := fun q e => by
      rw [← hA]; split
      · exact e.grow _
      · exact e
    -- the slot itself is asked, or right
    have own : Asked A pc.toNat ∨ ∃ ts, (∀ t ∈ ts, Edge F m t) ∧ (Stops p text pc.toNat (IrOpView.word0 r).toUInt8 ts ∨
        (Leads p text pc.toNat (IrOpView.word0 r).toUInt8 ts ∧ IrOpView.byte0 (SlotWord.lo p pc) ≠ 10 ∧ IrOpView.byte0 (SlotWord.lo p pc) ≠ 18)) := by
      by_cases h0 : IrOpView.word0 r &&& 256 = 0
      · obtain ⟨ts, h1, h2⟩ := r2 h0
        refine .inr ⟨ts, fun t ht => ?_, h2⟩
        rcases h1 t ht with ⟨a, b⟩ | ⟨a, b⟩
        · refine gf _ _ ?_
          rw [← hE, ite_eq_left (by rw [bne_iff_ne]; exact a), b, ← hk]; exact Edge.last I.edges_size _ _
        · rw [← hF, ite_eq_left (by rw [bne_iff_ne]; exact a), b, ← hk]; exact Edge.last es _ _
      · refine .inl ?_
        rw [← hA, ite_eq_left (by rw [bne_iff_ne]; exact h0)]; exact Asked.last I.asked_size _ _
    have J : WalkInv p text recs F A (pc + 1).toNat (IrOpView.word0 r).toUInt8 m := by
      rw [pc1]
      refine I.next (fun j t e => gf j t (ge j t e)) ga r1 fs as ?_
      rcases own with t | ⟨ts, h1, h2⟩
      · exact .inl (.inl t)
      · exact .inr ⟨I.start_le, ts, h1, h2.imp id (·.1)⟩
    by_cases ht : (IrOpView.byte0 (SlotWord.lo p pc) == 10 || IrOpView.byte0 (SlotWord.lo p pc) == 18) = true
    · rw [ite_eq_left ht]
      refine walk_spec p text hN n (pc + 1) (k + 1) 0 _ _ _ _ (m + 1) (by omega) k1 (by omega) (J.start (J.close fun q hq => ?_))
      have : q = pc.toNat := by omega
      subst this
      rcases own with t | ⟨ts, h1, h2 | ⟨_, t1, t2⟩⟩
      · exact .inr (.inl (.inl t))
      · exact .inr (.inr ⟨ts, h1, h2⟩)
      · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at ht
        exact absurd ht (by rintro (h | h) <;> contradiction)
    · rw [ite_eq_right ht]
      exact walk_spec p text hN n (pc + 1) k _ _ _ _ _ m (by omega) hk (by omega) J

/-! ### The codes are those of the pieces -/

theorem spread_byte (c : UInt8) (k : Nat) (hk : k < 8) : ((spread c) >>> (8 * k).toUInt64).toUInt8 = c := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert c <;> exact SlotWord.tag_all (by decide +kernel)

theorem off0 (s : UInt32) : SlotWord.off 0 s = s.toNat := by rw [SlotWord.off_eq (by decide)]; simp

theorem fill_spec (c : UInt8) (e : UInt32) (he : e.toNat < 2 ^ 31) : ∀ (n : Nat) (s : UInt32) (D : ByteArray), e.toNat + 8 ≤ D.size → e.toNat < s.toNat + 8 * n →
    (fill (spread c) e n s D).size = D.size ∧ (∀ q, q < s.toNat → (fill (spread c) e n s D).get! q = D.get! q) ∧
      ∀ q, s.toNat ≤ q → q < e.toNat → (fill (spread c) e n s D).get! q = c
  | 0, s, D, _, h => ⟨rfl, fun _ _ => rfl, fun q h1 h2 => by omega⟩
  | n + 1, s, D, hD, h => by
    unfold fill
    split
    · rename_i hlt
      have hlt := UInt32.lt_iff_toNat_lt.mp hlt
      have s8 : (s + 8).toNat = s.toNat + 8 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change s.toNat + 8 < _; omega)
      rw [off0]
      obtain ⟨h1, h2, h3⟩ := fill_spec c e he n (s + 8) (FastByteSlab.baWriteU64LE D s.toNat (spread c)) (by rw [FastByteSlab.baWriteU64LE_size]; exact hD) (by omega)
      rw [FastByteSlab.baWriteU64LE_size] at h1
      refine ⟨h1, fun q hq => ?_, fun q hq he' => ?_⟩
      · rw [h2 q (by omega)]; exact FastByteSlab.baWriteU64LE_get!_out _ _ _ _ (by omega)
      · by_cases hq8 : q < s.toNat + 8
        · rw [h2 q (by omega)]
          obtain ⟨k, rfl⟩ : ∃ k, q = s.toNat + k := ⟨q - s.toNat, by omega⟩
          rw [FlatSlab.write_get _ (by omega) (by omega)]
          exact spread_byte c k (by omega)
        · exact h3 q (by omega) he'
    · rename_i hge
      have hge : ¬ s.toNat < e.toNat := fun h => hge (UInt32.lt_iff_toNat_lt.mpr h)
      exact ⟨rfl, fun _ _ => rfl, fun q h1 h2 => by omega⟩

theorem get_push {b : ByteArray} (v : UInt8) {i : Nat} (h : i < b.size) : (b.push v).get! i = b.get! i := FlatSlab.get_push_lt b v h

/-- The slots of piece `j` have the code that `cs` says, with room for what the piece writes. -/
def Good (recs D cs : ByteArray) (j : Nat) : Prop := rank (topOf recs j) ≤ count (cs.get! j) ∧ ∀ q, startOf recs j ≤ q → q < stopOf recs j → D.get! q = cs.get! j

theorem paint_spec (recs tops up : ByteArray) (n e : UInt32) (hn : n.toNat < 2 ^ 31) : ∀ (m j : Nat) (s : UInt32) (D cs : ByteArray), D.size = n.toNat + 8 → s.toNat = startOf recs j → cs.size = j →
    (∀ i, i < j → stopOf recs i ≤ s.toNat ∧ Good recs D cs i) → (paint recs tops up n e m j s D cs).1.size = n.toNat + 8 →
    ∀ i, i < j + m → Good recs (paint recs tops up n e m j s D cs).1 (paint recs tops up n e m j s D cs).2 i
  | 0, j, s, D, cs, _, _, _, h, _, i, hi => (h i hi).2
  | m + 1, j, s, D, cs, hD, hs, hcs, h, hz, i, hi => by
    unfold paint at hz ⊢
    dsimp only at hz ⊢
    generalize (rank (tops.get! (get up j.toUInt32).toNat)).toUInt8 + (if (get up j.toUInt32 == e) = true then 8 else 0) = c at hz ⊢
    by_cases hc : (decide (s ≤ IrOpView.word0 (rq recs j)) && decide (IrOpView.word0 (rq recs j) ≤ n) &&
        decide (rank (IrOpView.word1 (rq recs j)).toUInt8 ≤ count c)) = true
    · rw [ite_eq_left hc] at hz ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have h1 := UInt32.le_iff_toNat_le.mp h1
      have h2 := UInt32.le_iff_toNat_le.mp h2
      have ht : (IrOpView.word0 (rq recs j)).toNat = stopOf recs j := rfl
      have hf : (IrOpView.word0 (rq recs j)).toNat < s.toNat + 8 * ((IrOpView.word0 (rq recs j) - s) >>> 3).toNat.succ := by
        rw [UInt32.toNat_shiftRight, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h1), show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftRight_eq_div_pow]
        omega
      obtain ⟨f1, f2, f3⟩ := fill_spec c (IrOpView.word0 (rq recs j)) (by omega) _ s D (by omega) hf
      refine paint_spec recs tops up n e hn m (j + 1) _ _ _ (by rw [f1]; exact hD) rfl (by rw [ByteArray.size_push, hcs]) (fun i hi => ?_) hz i (by omega)
      by_cases e : i = j
      · subst e
        have hg : (cs.push c).get! i = c := by rw [← hcs]; exact FlatSlab.get_push_self cs c
        unfold Good
        rw [hg]
        exact ⟨Nat.le_refl _, h3, fun q q1 q2 => f3 q (by omega) q2⟩
      · obtain ⟨g1, g2, g3⟩ := h i (by omega)
        unfold Good
        rw [get_push c (by omega)]
        exact ⟨by omega, g2, fun q q1 q2 => by rw [f2 q (by omega)]; exact g3 q q1 q2⟩
    · rw [ite_eq_right hc, show (ByteArray.empty, ByteArray.empty).1.size = 0 from rfl] at hz; omega

/-! ### The edges, and the slots that are asked -/

theorem ties_spec {p : PackedIrProg} {D cs edges : ByteArray} {n : UInt32} (hn : n.toNat = p.numSlots) : ∀ m, ties D cs edges n m = true → ∀ a, a < m →
    same p D (cs.get! (IrOpView.word1 (rq edges a)).toNat) (IrOpView.word0 (rq edges a)).toNat = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h, a, ha => by
    unfold ties at h
    dsimp only at h
    split at h
    · rename_i hc
      by_cases e : a = m
      · subst e
        unfold same
        rw [← hn, ← decide_eq_decide.mpr UInt32.le_iff_toNat_le]; exact hc
      · exact ties_spec hn m h a (by omega)
    · cases h

theorem asks_spec {p : PackedIrProg} {D asked : ByteArray} {text : Bool} {n : UInt32} (hn : n.toNat = p.numSlots) (hN : p.numSlots < 2 ^ 31) :
    ∀ m, asks p D asked text n m = true → ∀ a, a < m → (IrOpView.word0 (rq asked a)).toNat < p.numSlots →
      slotOk p D text (IrOpView.word0 (rq asked a)).toNat (codeAt D (IrOpView.word0 (rq asked a)).toNat)
        (codeAt D ((IrOpView.word0 (rq asked a)).toNat + 1) == codeAt D (IrOpView.word0 (rq asked a)).toNat || decide (p.numSlots ≤ (IrOpView.word0 (rq asked a)).toNat + 1)) = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, h, a, ha, hq => by
    unfold asks at h
    dsimp only at h
    split at h
    · rename_i hc
      by_cases e : a = m
      · subst e
        generalize IrOpView.word0 (rq asked a) = pc at hc hq ⊢
        have pc1 : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change pc.toNat + 1 < _; omega)
        have on : decide (n ≤ pc + 1) = decide (p.numSlots ≤ pc.toNat + 1) := decide_eq_decide.mpr (by rw [UInt32.le_iff_toNat_le, pc1, hn])
        rw [pc1, on] at hc
        exact hc
      · exact asks_spec hn hN m h a (by omega) hq
    · cases h

/-! ### All together -/

/-- `checkW` is the question of every slot. -/
theorem checkW_of_slots {p : PackedIrProg} {D : ByteArray} {text : Bool} : ∀ n, (∀ q, q < n → slotOk p D text q (codeAt D q) (codeAt D (q + 1) == codeAt D q || decide (p.numSlots ≤ q + 1)) = true) →
    checkW p D text n (codeAt D n) = true
  | 0, _ => rfl
  | pc + 1, h => by
    have ih := checkW_of_slots pc fun q hq => h q (by omega)
    have h := h pc (by omega)
    unfold checkW
    unfold slotOk at h
    dsimp only at h ⊢
    split
    · rename_i hs
      rw [ite_eq_left hs] at h
      rw [ite_eq_left h]; exact ih
    · exact ih

theorem codeAt_get {D : ByteArray} {q : Nat} (h : q < D.size) : codeAt D q = D.get! q := by
  unfold codeAt
  rw [dite_eq_left h]
  exact (getElem!_pos D.data q h).symm

/-- **The codes that `find` returns are right.** -/
theorem find_ok (p : PackedIrProg) (callx : Bool) : find p callx = .empty ∨ check p (codeAt (find p callx)) callx = true := by
  unfold find
  dsimp only
  split
  · exact .inl rfl
  rename_i hb
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_le] at hb
  obtain ⟨⟨_, _⟩, hN⟩ := hb
  have hn : p.numSlots.toUInt32.toNat = p.numSlots := Nat.mod_eq_of_lt (by omega)
  have e0 : ∀ c, (ByteArray.emptyWithCapacity c).size = 0 := fun _ => rfl
  obtain ⟨w1, w4, w2, w3⟩ := walk_spec p callx hN p.numSlots 0 0 0 (ElfReloc.zeroByteArray (4 * p.numSlots)) (ByteArray.emptyWithCapacity (p.numSlots + 64))
    (ByteArray.emptyWithCapacity (3 * p.numSlots + 64)) (ByteArray.emptyWithCapacity (p.numSlots / 2 + 64)) 0 (Nat.zero_add _) rfl (Nat.le_refl _)
    ⟨rfl, rfl, rfl, Nat.le_refl _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  generalize walk p (opcodeKinds p.version) callx p.numSlots 0 0 0 _ _ _ _ = W at w1 w2 w3 w4
  obtain ⟨piece, recs, edges, asked⟩ := W
  dsimp only at w1 w2 w3 w4 ⊢
  generalize join p _ _ _ _ _ _ _ _ _ = J
  obtain ⟨tops0, up0⟩ := J
  dsimp only
  generalize settle recs _ _ _ _ = G
  obtain ⟨tops, up⟩ := G
  dsimp only
  have P := paint_spec recs tops up p.numSlots.toUInt32 (get up (get piece p.entryPc.toUInt32)) (by omega) (recs.size / 8) 0 0 (ElfReloc.zeroByteArray (p.numSlots + 8))
    (ByteArray.emptyWithCapacity (recs.size / 8 + 1)) (by rw [ElfReloc.zeroByteArray_size, hn]) rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _))
  generalize paint recs tops up p.numSlots.toUInt32 _ (recs.size / 8) 0 0 _ _ = DC at P
  obtain ⟨D, cs⟩ := DC
  dsimp only at P ⊢
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨c1, c4⟩, c2⟩, c3⟩ := hc
    right
    unfold check
    rw [c3, Bool.true_and, ← checkW_eq p D callx p.numSlots _ rfl]
    have P := P (by rw [hn]; exact c1)
    refine checkW_of_slots _ fun q hq => ?_
    rcases w3 q hq with ⟨a, a1, a2⟩ | ⟨j, j1, j2, j3, ts, j5, j4⟩
    · have := asks_spec hn hN _ c2 a (by omega) (by rw [a2]; exact hq)
      rw [a2] at this; exact this
    · obtain ⟨g1, g2⟩ := P j (by omega)
      have ht : ∀ t ∈ ts, same p D (cs.get! j) t = true := fun t h => by
        obtain ⟨a, e1, e2, e3⟩ := j5 t h
        have := ties_spec hn _ c4 a (by omega)
        rw [e2, e3] at this; exact this
      rw [codeAt_get (by omega), g2 q j2 j3]
      rcases j4 with f | ⟨f, g⟩
      · exact f D _ _ g1 ht
      · have on : (codeAt D (q + 1) == cs.get! j || decide (p.numSlots ≤ q + 1)) = true := by
          rcases g with g | g
          · rw [codeAt_get (by omega), g2 (q + 1) (by omega) g]; simp
          · rw [decide_eq_true (by omega : p.numSlots ≤ q + 1), Bool.or_true]
        rw [on]; exact f D _ g1 ht
  · exact .inl rfl

/-- Slot by slot, whether there is a `callx`. -/
def hasCallx (p : PackedIrProg) : Nat → Bool
  | 0 => false
  | pc + 1 => (p.getSlot pc matches .callReg _) || hasCallx p pc

/-- `hasCallx`, by the slots' tags. -/
def hasCallxW (p : PackedIrProg) : Nat → Bool
  | 0 => false
  | pc + 1 => (decide (16 * pc + 16 ≤ p.slots.size) && IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) == 17) || hasCallxW p pc

theorem hasCallxW_eq : @hasCallx = @hasCallxW := by
  funext p n
  induction n with
  | zero => rfl
  | succ pc ih =>
    unfold hasCallx hasCallxW
    rw [ih, Reach.getSlot_eq_words p pc]
    congr 1
    by_cases h : 16 * pc + 16 ≤ p.slots.size
    · simp only [h, ↓reduceIte, decide_true, Bool.true_and]
      unfold IrOpView.decodeSlot
      generalize IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) = tag
      by_cases e : tag = 17
      · subst e; rfl
      · rw [beq_eq_false_iff_ne.mpr e]
        split
        · rename_i he
          split at he <;> first | exact absurd rfl e | cases he
        · rfl
    · simp [h]

/-- **The codes of a program.** The empty table is `all` for every slot. -/
def frameSaves (p : PackedIrProg) : ByteArray :=
  let callx := hasCallx p p.numSlots
  let codes := find p callx
  if check p (codeAt codes) callx then codes else .empty

/-- `find` checks what it returns. -/
def frameSavesW (p : PackedIrProg) : ByteArray := find p (hasCallxW p p.numSlots)

@[csimp] theorem frameSaves_eq_words : @frameSaves = @frameSavesW := by
  funext p
  unfold frameSaves frameSavesW
  dsimp only
  rw [hasCallxW_eq]
  rcases find_ok p (hasCallxW p p.numSlots) with h | h
  · rw [h]; split <;> rfl
  · rw [ite_eq_left h]

#trjitt_verify_axioms frameSaves_eq_words

end Trjitt.Backend.FrameSaves
