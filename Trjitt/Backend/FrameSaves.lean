/- SPDX-License-Identifier: Apache-2.0 -/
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

/-- Both passes classify the same raw opcodes. Construct each version's
    table once from the specification, including all the rare cases. -/
private def kinds (v : Version) : Array UInt8 :=
  Array.ofFn fun i : Fin 256 => rawKind v i.val.toUInt8

-- Separate constants keep the compiler from combining the four arms
-- into a call to `kinds v` at every slot.
private def kindsV0 := kinds .v0
private def kindsV1 := kinds .v1
private def kindsV2 := kinds .v2
private def kindsV3 := kinds .v3

@[inline] private def opcodeKinds (v : Version) : Array UInt8 :=
  match v with
  | .v0 => kindsV0
  | .v1 => kindsV1
  | .v2 => kindsV2
  | .v3 => kindsV3

@[inline] private def lookupKind (v : Version) (op : UInt8) : UInt8 :=
  (opcodeKinds v)[op.toNat]!

@[csimp] private theorem rawKind_eq_lookup : rawKind = lookupKind := by
  funext v op
  have same : opcodeKinds v = kinds v := by cases v <;> rfl
  unfold lookupKind
  rw [same, kinds, getElem!_pos _ _ (by rw [Array.size_ofFn]; exact op.toNat_lt), Array.getElem_ofFn]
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

/-- Count down in a machine register. The conversion at the use site also
    bounds all slot offsets, including the offset of the next text word. -/
private def checkDown (p : PackedIrProg) (codes : ByteArray) (text : Bool)
    (n : UInt32) (d : UInt8) : Bool :=
  if n = 0 then true else
    let i := n - 1
    let pc := i.toNat
    let c := codeAt codes pc
    if 16 * pc + 16 ≤ p.slots.size then
      let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
      let hi := FastByteSlab.baReadU64LE p.slots (16 * pc + 8)
      let on := d == c || decide (p.numSlots ≤ pc + 1)
      if decide (touchW lo hi ≤ count c) && nextW pc lo hi on (same p codes c) &&
          (!text || p.isLeader pc || IrOpView.byte0 lo == 0 || textW p codes pc lo hi c on) then checkDown p codes text i c else false
    else checkDown p codes text i c
termination_by n.toNat
decreasing_by
  all_goals
    have hpos : n.toNat ≠ 0 := fun hz => (by assumption : n ≠ 0) (UInt32.toNat_inj.mp hz)
    have hone : (1 : UInt32) ≤ n := by change 1 ≤ n.toNat; omega
    rw [UInt32.toNat_sub_of_le _ _ hone]
    change n.toNat - 1 < n.toNat
    omega

private theorem checkDown_eq (p : PackedIrProg) (codes : ByteArray) (text : Bool)
    (n : Nat) (hn : n < 2^32) (d : UInt8) :
    checkDown p codes text n.toUInt32 d = checkW p codes text n d := by
  induction n generalizing d with
  | zero => rw [checkDown, checkW]; rfl
  | succ n ih =>
    have val : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega : n < 2^32)
    have succ : (n + 1).toUInt32.toNat = n + 1 := Nat.mod_eq_of_lt hn
    have nz : (n + 1).toUInt32 ≠ 0 := by
      intro h
      rw [h] at succ
      exact Nat.succ_ne_zero n succ.symm
    have sub : (n + 1).toUInt32 - 1 = n.toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by change 1 ≤ (n+1).toUInt32.toNat; omega), succ, val]
      rfl
    rw [checkDown, checkW]
    simp only [nz, ↓reduceIte, sub, val, ih (by omega)]

private def checkFast (p : PackedIrProg) (codes : ByteArray) (text : Bool) (n : Nat) (d : UInt8) : Bool :=
  if n < 2^32 then checkDown p codes text n.toUInt32 d else checkW p codes text n d

@[csimp] private theorem checkW_eq_fast : checkW = checkFast := by
  funext p codes text n d
  unfold checkFast
  split
  · exact (checkDown_eq p codes text n (by assumption) d).symm
  · rfl

#trjitt_verify_axioms checkW_eq_fast

/-! ## 4. A proposal -/

/-- The piece of slot `i`: a table of 32-bit words, or each slot costs a push and each lookup a reference count. -/
@[inline] def pieceAt (piece : ByteArray) (i : Nat) : Nat := (FastByteSlab.baReadU32LE piece (4 * i)).toNat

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

/-- What cutting finds: the piece of each slot, what each piece writes, the slots with branches, and those whose text needs a look of its own. -/
structure Pieces where
  piece    : ByteArray
  writes   : Array Nat
  branches : Array Nat
  texts    : Array Nat

/-- Advance a single piece. Keep the four arrays as separate arguments
    across the tail call, including on the path that closes a piece. -/
@[macro_inline] private def cutStep (p : PackedIrProg) (callx : Bool) (pc : Nat)
    (piece : ByteArray) (writes brs texts : Array Nat) (w : Nat)
    (nextPiece : ByteArray → Array Nat → Array Nat → Array Nat → Nat → Bool → Pieces) : Pieces :=
  let piece := FastByteSlab.baWriteU32LE piece (4 * pc) writes.size.toUInt32
  if 16 * pc + 16 ≤ p.slots.size then
    let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
    let t := touchW lo (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))
    let w := if w < t then t else w
    let tag := IrOpView.byte0 lo
    let brs := if 10 ≤ tag && (tag < 15 || 28 ≤ tag) then brs.push pc else brs
    if callx && tag != 0 && !p.isLeader pc && pc * 8 + 8 ≤ p.rawText.size then
      let raw := FastByteSlab.baReadU64LE p.rawText (pc * 8)
      let kind := rawKind p.version (rawOpc raw)
      let texts := if apart kind raw lo then texts.push pc else texts
      let t := if kind == 1 || kind == 6 then rank (rawDst raw) else if kind == 7 && rawSrc raw != 1 then 4 else 0
      let w := if w < t then t else w
      if tag == 10 || tag == 18 then nextPiece piece (writes.push w) brs texts 0 false
      else nextPiece piece writes brs texts w true
    else
      if tag == 10 || tag == 18 then nextPiece piece (writes.push w) brs texts 0 false
      else nextPiece piece writes brs texts w true
  else nextPiece piece writes brs texts w true

/-- Cut the slots from `pc` on behind every operation that control does not run past. `w` is what the last piece writes so far, when it has
    slots (`last`). The text counts when there is a `callx`. -/
def cut (p : PackedIrProg) (callx : Bool) : Nat → Nat → ByteArray → Array Nat → Array Nat → Array Nat → Nat → Bool → Pieces
  | 0, _, piece, writes, brs, texts, w, last => ⟨piece, if last then writes.push w else writes, brs, texts⟩
  | n + 1, pc, piece, writes, brs, texts, w, _ =>
    cutStep p callx pc piece writes brs texts w (cut p callx n (pc + 1))

private def cutTo (p : PackedIrProg) (callx : Bool) (stop pc : UInt32)
    (piece : ByteArray) (writes brs texts : Array Nat) (w : Nat) (last : Bool) : Pieces :=
  if pc < stop then
    cutStep p callx pc.toNat piece writes brs texts w (cutTo p callx stop (pc + 1))
  else ⟨piece, if last then writes.push w else writes, brs, texts⟩
termination_by stop.toNat - pc.toNat
decreasing_by
  have lt := UInt32.lt_iff_toNat_lt.mp (by assumption : pc < stop)
  have lim := stop.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Connect piece `k` with that of slot `i`. -/
@[inline] def meet (n : Nat) (piece : ByteArray) (k : Nat) (up : Array Nat) (i : Nat) : Array Nat :=
  if i < n then
    let j := pieceAt piece i
    if j == k then up else Partition.link (2 * up.size) up k j
  else up

/-- Connect the two ends of every branch, for the slots of `brs` from the `i`-th on. -/
def join (p : PackedIrProg) (piece : ByteArray) (brs : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, up => up
  | n + 1, i, up =>
    let pc := brs[i]!
    let k := pieceAt piece pc
    let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
    let tag := IrOpView.byte0 lo
    if tag < 15 then
      join p piece brs n (i + 1) (meet p.numSlots piece k up (jumpTargetPc pc (Int16.ofUInt16 (IrOpView.half2 lo))))
    else
      join p piece brs n (i + 1)
        ((next pc (IrOpView.decodeSlot lo (FastByteSlab.baReadU64LE p.slots (16 * pc + 8)))).foldl (meet p.numSlots piece k) up)

/-- Piece `k` writes `t` too. -/
@[inline] def raise (writes : Array Nat) (k t : Nat) : Array Nat := if writes[k]! < t then writes.set! k t else writes

/-- The callee of a direct call in slot `pc`, or no slot. -/
@[inline] def called (p : PackedIrProg) (pc : Nat) : Nat :=
  if 16 * pc + 16 ≤ p.slots.size && IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) == 15 then
    (IrOpView.word0 (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))).toNat
  else p.numSlots

/-- What the text adds at the slots of `texts` from the `i`-th on: what its instructions write and where they lead. Where a call of the text leaves
    another return address than the call of its slot, the callee of the slot saves all. -/
def textJoin (p : PackedIrProg) (piece : ByteArray) (texts : Array Nat) : Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, writes, up => (writes, up)
  | n + 1, i, writes, up =>
    let pc := texts[i]!
    let k := pieceAt piece pc
    match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
    | .error _ => textJoin p piece texts n (i + 1) writes up
    | .ok insn =>
      let op := IrOpView.ofInsn insn
      let writes := raise writes k (touch op)
      let up := (next pc op).foldl (meet p.numSlots piece k) up
      let v := called p pc
      let differs := v < p.numSlots && match op with
        | .callImm u => !p.isLeader u.toNat || u.toNat != v
        | .callReg _ => true
        | _ => false
      textJoin p piece texts n (i + 1) (if differs then raise writes (pieceAt piece v) 5 else writes) up

/-- The first piece of a class writes what any of them does. -/
def gather (up : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, writes => writes
  | n + 1, k, writes => gather up n (k + 1) (raise writes up[k]! writes[k]!)

/-- The code of each slot from `pc` on. `c` is the code of piece `k`, that of the slot before. -/
def paint (piece : ByteArray) (up writes : Array Nat) : Nat → Nat → Nat → UInt8 → ByteArray → ByteArray
  | 0, _, _, _, out => out
  | n + 1, pc, k, c, out =>
    let j := pieceAt piece pc
    let c := if j == k then c else writes[up[j]!]!.toUInt8
    paint piece up writes n (pc + 1) j c (if c == 0 then out else out.set! pc c)

private def paintTo (piece : ByteArray) (up writes : Array Nat) (stop pc : UInt32)
    (k : Nat) (c : UInt8) (out : ByteArray) : ByteArray :=
  if pc < stop then
    let j := pieceAt piece pc.toNat
    let c := if j == k then c else writes[up[j]!]!.toUInt8
    paintTo piece up writes stop (pc + 1) j c (if c == 0 then out else out.set! pc.toNat c)
  else out
termination_by stop.toNat - pc.toNat
decreasing_by
  have lt := UInt32.lt_iff_toNat_lt.mp (by assumption : pc < stop)
  have lim := stop.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Codes for the slots of `p`. `callx` says whether it has a `callx`. Nothing is proved about it, so nothing should ever unfold it. -/
@[irreducible] def find (p : PackedIrProg) (callx : Bool) : ByteArray :=
  let n := p.numSlots
  if n == 0 || p.entryPc >= n then .empty else
  let buf := ElfReloc.zeroByteArray (4 * n)
  let ⟨piece, writes, brs, texts⟩ :=
    if n < 2^32 then cutTo p callx n.toUInt32 0 buf #[] #[] #[] 0 false
    else cut p callx n 0 buf #[] #[] #[] 0 false
  let size := writes.size
  let up := join p piece brs brs.size 0 (Array.range size)
  let (writes, up) := textJoin p piece texts texts.size 0 writes up
  let up := Partition.flatten size 0 up
  let writes := gather up size 0 writes
  let writes := writes.modify up[pieceAt piece p.entryPc]! (· + 8)
  let out := ElfReloc.zeroByteArray n
  if n < 2^32 then paintTo piece up writes n.toUInt32 0 size 0 out
  else paint piece up writes n 0 size 0 out

/-- Slot by slot, whether there is a `callx`. -/
def hasCallx (p : PackedIrProg) : Nat → Bool
  | 0 => false
  | pc + 1 => (p.getSlot pc matches .callReg _) || hasCallx p pc

/-- **The codes of a program.** The empty table is `all` for every slot. -/
def frameSaves (p : PackedIrProg) : ByteArray :=
  let callx := hasCallx p p.numSlots
  let codes := find p callx
  if check p (codeAt codes) callx then codes else .empty

/-! ## 5. The check over the words is the check -/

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

/-- `frameSaves`, which takes an operation apart only when its words are of a rare kind. -/
def frameSavesW (p : PackedIrProg) : ByteArray :=
  let callx := hasCallxW p p.numSlots
  let codes := find p callx
  if outer (codeAt codes p.entryPc) && checkW p codes callx p.numSlots (codeAt codes p.numSlots) then codes else .empty

@[csimp] theorem frameSaves_eq_words : @frameSaves = @frameSavesW := by
  funext p
  unfold frameSaves frameSavesW check
  dsimp only
  rw [hasCallxW_eq, checkW_eq _ _ _ _ _ rfl]

end Trjitt.Backend.FrameSaves
