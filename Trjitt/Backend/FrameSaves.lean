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

/-- The highest register that a frame with code `c` leaves room to write. -/
@[inline] def limit (c : UInt8) : UInt8 := let k := c &&& 7; if k ≥ 5 then 255 else 5 + k

/-- Most slots: the operation goes on to the next slot, writes no register beyond `lim`, and the text, where it counts, does so too. By tag: 1 to 5, 7, 21 and
    25 write their destination, and 8, 9, 15, 17, 19, 22 to 24, 26 and 27 no register. -/
@[inline] def quick (p : PackedIrProg) (text : Bool) (pc : UInt32) (lo : UInt64) (lim : UInt8) : Bool :=
  let tag := IrOpView.byte0 lo
  SlotWord.among 0x0fea83be tag && (!SlotWord.among 0x022000be tag || IrOpView.byte2 lo ≤ lim) &&
    (!text || p.isLeader pc.toNat ||
      let w := SlotWord.raw p pc
      let kind := rawKind p.version (rawOpc w)
      kind == 2 || (kind == 1 && rawDst w ≤ lim))

/-- What `checkW` asks of slot `pc`. -/
@[noinline] def slotOk (p : PackedIrProg) (codes : ByteArray) (text : Bool) (pc : Nat) (c : UInt8) (on : Bool) : Bool :=
  if 16 * pc + 16 ≤ p.slots.size then
    let lo := FastByteSlab.baReadU64LE p.slots (16 * pc)
    let hi := FastByteSlab.baReadU64LE p.slots (16 * pc + 8)
    decide (touchW lo hi ≤ count c) && nextW pc lo hi on (same p codes c) &&
      (!text || p.isLeader pc || IrOpView.byte0 lo == 0 || textW p codes pc lo hi c on)
  else true

/-- `checkW`, which asks the short question first. `i` is the slot below `n`. -/
def checkDown (p : PackedIrProg) (codes : ByteArray) (text : Bool) : Nat → UInt32 → UInt8 → Bool
  | 0, _, _ => true
  | pc + 1, i, d =>
    let c := codeAt codes pc
    if (d == c && quick p text i (SlotWord.lo p i) (limit c)) || slotOk p codes text pc c (d == c || decide (p.numSlots ≤ pc + 1)) then
      checkDown p codes text pc (i - 1) c
    else false

private def checkFast (p : PackedIrProg) (codes : ByteArray) (text : Bool) (n : Nat) (d : UInt8) : Bool :=
  if n < 2^31 then checkDown p codes text n (n.toUInt32 - 1) d else checkW p codes text n d

theorem limit_ok {r c : UInt8} (h : r ≤ limit c) : rank r ≤ count c := by
  have hr := r.toNat_lt
  have h := UInt8.le_iff_toNat_le.mp h
  unfold limit at h
  unfold rank count
  dsimp only at h
  by_cases h5 : c &&& 7 ≥ 5
  · have h5 := UInt8.le_iff_toNat_le.mp h5
    change 5 ≤ (c &&& 7).toNat at h5
    rw [Nat.min_eq_right h5]
    split
    · omega
    · split
      · rename_i h11; have := UInt8.lt_iff_toNat_lt.mp h11; change r.toNat < 11 at this; omega
      · exact Nat.le_refl _
  · rw [ite_eq_right h5] at h
    have h5' : (c &&& 7).toNat < 5 := Nat.not_le.mp fun e => h5 (UInt8.le_iff_toNat_le.mpr e)
    rw [UInt8.toNat_add, show (5 : UInt8).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.min_eq_left (by omega)]
    split
    · omega
    · split
      · omega
      · rename_i h11
        exact absurd (UInt8.lt_iff_toNat_lt.mpr (by change r.toNat < 11; omega)) h11

theorem quick_tags : ∀ t : UInt8, SlotWord.among 0x0fea83be t = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 7 || t == 8 || t == 9 || t == 15 || t == 17 || t == 19 ||
    t == 21 || t == 22 || t == 23 || t == 24 || t == 25 || t == 26 || t == 27) := SlotWord.tag_all (by decide +kernel)

theorem write_tags : ∀ t : UInt8, SlotWord.among 0x022000be t = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 7 || t == 21 || t == 25) :=
  SlotWord.tag_all (by decide +kernel)

theorem quick_ok {p : PackedIrProg} {codes : ByteArray} {text : Bool} {i : UInt32} {pc : Nat} {c : UInt8} (hi : i.toNat = pc)
    (h : quick p text i (SlotWord.lo p i) (limit c) = true) : slotOk p codes text pc c true = true := by
  subst hi
  unfold quick at h
  dsimp only at h
  rw [SlotWord.lo_eq, SlotWord.raw_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold slotOk
  split
  · dsimp only
    generalize FastByteSlab.baReadU64LE p.slots (16 * i.toNat) = lo at h1 h2 h3 ⊢
    generalize FastByteSlab.baReadU64LE p.slots (16 * i.toNat + 8) = hi
    rw [Bool.and_eq_true, Bool.and_eq_true]
    rw [quick_tags] at h1
    rw [write_tags] at h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine decide_eq_true ?_
      unfold touchW
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases h1 with ((((((((((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t <;> rw [t] at h2 ⊢ <;>
        first | exact Nat.zero_le _ | exact limit_ok (h2.resolve_left (by decide))
    · unfold nextW
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with ((((((((((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) | t <;> rw [t] <;> rfl
    · rw [Bool.or_eq_true] at h3 ⊢
      rcases h3 with h3 | h3
      · left; rw [Bool.or_eq_true]; exact .inl h3
      · right
        unfold textW
        split
        · dsimp only
          generalize FastByteSlab.baReadU64LE p.rawText (i.toNat * 8) = w at h3 ⊢
          rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at h3
          rcases h3 with h3 | ⟨h3, h4⟩
          · rw [h3]; rfl
          · rw [h3]
            show (decide _ && true) = true
            rw [decide_eq_true (limit_ok h4)]; rfl
        · rfl
  · rfl

theorem checkDown_eq (p : PackedIrProg) (codes : ByteArray) (text : Bool) :
    ∀ (n : Nat) (i : UInt32) (d : UInt8), n < 2 ^ 31 → (0 < n → i.toNat = n - 1) → checkDown p codes text n i d = checkW p codes text n d
  | 0, _, _, _, _ => rfl
  | pc + 1, i, d, hn, hi => by
    have hi : i.toNat = pc := hi (Nat.succ_pos _)
    unfold checkDown checkW
    dsimp only
    rw [checkDown_eq p codes text pc (i - 1) _ (by omega) fun h => by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ i.toNat; omega)), hi]; rfl]
    have e : (d == codeAt codes pc && quick p text i (SlotWord.lo p i) (limit (codeAt codes pc)) ||
        slotOk p codes text pc (codeAt codes pc) (d == codeAt codes pc || decide (p.numSlots ≤ pc + 1))) =
        slotOk p codes text pc (codeAt codes pc) (d == codeAt codes pc || decide (p.numSlots ≤ pc + 1)) := by
      cases h : d == codeAt codes pc && quick p text i (SlotWord.lo p i) (limit (codeAt codes pc))
      · rfl
      · rw [Bool.and_eq_true] at h
        rw [h.1]; exact (quick_ok hi h.2).symm
    rw [e]
    unfold slotOk
    by_cases hs : 16 * pc + 16 ≤ p.slots.size
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]

@[csimp] theorem checkW_eq_fast : @checkW = @checkFast := by
  funext p codes text n d
  unfold checkFast
  split
  · rename_i h
    have hn : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega)
    refine (checkDown_eq p codes text n _ d h fun h0 => ?_).symm
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hn]; exact h0)), hn]; rfl
  · rfl

#trjitt_verify_axioms checkW_eq_fast

/-! ## 4. A proposal

Tables of words, by slot or by piece, each its own argument of the loops. -/

open SlotWord (get put jump)

/-- `rank` of a register below 16, from a table of nibbles. -/
@[inline] def rankOf (r : UInt8) : UInt8 := ((0x5555554321000000 : UInt64) >>> ((r &&& 15).toUInt64 <<< 2)).toUInt8 &&& 15

@[inline] def most (a b : UInt8) : UInt8 := if a < b then b else a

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

/-- What cutting finds: the piece of each slot, what each piece writes, the slots with branches, and those whose text needs a look of its own, with the
    numbers of pieces, branches and texts. -/
structure Pieces where
  piece    : ByteArray
  writes   : ByteArray
  branches : ByteArray
  texts    : ByteArray
  pieces   : UInt32
  nbrs     : UInt32
  ntexts   : UInt32

/-- What the slot with first word `lo` writes. Only a macro is taken apart. -/
@[inline] def touchOf (p : PackedIrProg) (pc : UInt32) (lo : UInt64) : UInt8 :=
  let tag := IrOpView.byte0 lo
  if SlotWord.among 0x022000fe tag then rankOf (IrOpView.byte2 lo)
  else if tag < 28 then (if tag == 16 then 4 else if tag == 20 then 5 else 0)
  else if tag == 28 then rankOf (IrOpView.half3 lo).toUInt8
  else (touch (IrOpView.decodeSlot lo (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)))).toUInt8

/-- Cut the slots from `pc` on behind every operation that control does not run past. `k` is the piece, `w` what it writes so far, `last` whether it has slots.
    The text counts when there is a `callx`. -/
def cut (p : PackedIrProg) (callx : Bool) : Nat → UInt32 → UInt32 → UInt8 → Bool → UInt32 → UInt32 → ByteArray → ByteArray → ByteArray → ByteArray → Pieces
  | 0, _, k, w, last, nb, nt, piece, writes, brs, texts =>
    if last then ⟨piece, writes.set! k.toNat w, brs, texts, k + 1, nb, nt⟩ else ⟨piece, writes, brs, texts, k, nb, nt⟩
  | n + 1, pc, k, w, _, nb, nt, piece, writes, brs, texts =>
    let piece := put piece pc k
    let lo := SlotWord.lo p pc
    let tag := IrOpView.byte0 lo
    let w := most w (touchOf p pc lo)
    let branch := tag ≥ 10 && (tag < 15 || tag ≥ 28)
    let brs := if branch then put brs nb pc else brs
    let nb := if branch then nb + 1 else nb
    if callx && tag != 0 && !p.isLeader pc.toNat then
      let raw := SlotWord.raw p pc
      let kind := rawKind p.version (rawOpc raw)
      let own := apart kind raw lo && pc.toNat * 8 + 8 ≤ p.rawText.size
      let texts := if own then put texts nt pc else texts
      let nt := if own then nt + 1 else nt
      let w := if kind == 1 || kind == 6 then most w (rankOf (rawDst raw)) else if kind == 7 && rawSrc raw != 1 then most w 4 else w
      if tag == 10 || tag == 18 then cut p callx n (pc + 1) (k + 1) 0 false nb nt piece (writes.set! k.toNat w) brs texts
      else cut p callx n (pc + 1) k w true nb nt piece writes brs texts
    else if tag == 10 || tag == 18 then cut p callx n (pc + 1) (k + 1) 0 false nb nt piece (writes.set! k.toNat w) brs texts
    else cut p callx n (pc + 1) k w true nb nt piece writes brs texts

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

/-- Connect the two ends of every branch, for the slots of `brs` from the `i`-th on. -/
def join (p : PackedIrProg) (n : UInt32) (fuel : Nat) (piece brs : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, up => up
  | m + 1, i, up =>
    let pc := get brs i
    let k := get piece pc
    let lo := SlotWord.lo p pc
    let tag := IrOpView.byte0 lo
    if tag < 15 then join p n fuel piece brs m (i + 1) (meet n fuel piece k up (jump pc (IrOpView.half2 lo)))
    else if tag == 28 then join p n fuel piece brs m (i + 1) (meet n fuel piece k (meet n fuel piece k up (jump (pc + 1) (IrOpView.half2 lo))) (pc + 2))
    else
      let up := match MacroKind.ofU8 (IrOpView.byte1 lo) with
        | .pubkeyEqBranch => leap p n fuel piece k up pc
        | _ => meet n fuel piece k up (pc + (if IrOpView.byte2 lo == 0 then 1 else (IrOpView.byte2 lo).toUInt32))
      join p n fuel piece brs m (i + 1) up

/-- Piece `k` writes `t` too. -/
@[inline] def raise (writes : ByteArray) (k : UInt32) (t : UInt8) : ByteArray := if writes.get! k.toNat < t then writes.set! k.toNat t else writes

/-- The callee of a direct call in slot `pc`, or no slot. -/
@[inline] def called (p : PackedIrProg) (pc : UInt32) : UInt32 :=
  if IrOpView.byte0 (SlotWord.lo p pc) == 15 then IrOpView.word0 (FastByteSlab.baReadU64LE p.slots (16 * pc.toNat + 8)) else p.numSlots.toUInt32

/-- What the text adds at the slots of `texts` from the `i`-th on: what its instructions write and where they lead. Where a call of the text leaves
    another return address than the call of its slot, the callee of the slot saves all. -/
def textJoin (p : PackedIrProg) (n : UInt32) (fuel : Nat) (piece texts : ByteArray) : Nat → UInt32 → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, writes, up => (writes, up)
  | m + 1, i, writes, up =>
    let pc := get texts i
    let k := get piece pc
    let w := SlotWord.raw p pc
    let kind := rawKind p.version (rawOpc w)
    if kind == 3 then
      textJoin p n fuel piece texts m (i + 1) writes (meet n fuel piece k (meet n fuel piece k up (jump pc (w.toUInt32 >>> 16).toUInt16)) (pc + 1))
    else if kind == 4 then textJoin p n fuel piece texts m (i + 1) writes (meet n fuel piece k up (jump pc (w.toUInt32 >>> 16).toUInt16))
    else if kind == 1 || kind == 2 then textJoin p n fuel piece texts m (i + 1) writes (meet n fuel piece k up (pc + 1))
    else if kind == 7 && rawSrc w == 1 then
      -- below the text and beyond it are the same, in 32 bits
      let u := pc + 1 + rawImm w
      if u.toNat ≥ p.rawText.size / 8 then textJoin p n fuel piece texts m (i + 1) writes up
      else
        let up := meet n fuel piece k up (pc + 1)
        let v := called p pc
        textJoin p n fuel piece texts m (i + 1) (if v < n && (u != v || !p.isLeader u.toNat) then raise writes (get piece v) 5 else writes) up
    else
      match decodeAtWithMode p.version p.rawText pc.toNat p.version.staticSyscalls with
      | .error _ => textJoin p n fuel piece texts m (i + 1) writes up
      | .ok insn =>
        let op := IrOpView.ofInsn insn
        let writes := raise writes k (touch op).toUInt8
        let up := meets n fuel piece k up (next pc.toNat op)
        let v := called p pc
        let differs := v < n && match op with
          | .callImm u => !p.isLeader u.toNat || u != v
          | .callReg _ => true
          | _ => false
        textJoin p n fuel piece texts m (i + 1) (if differs then raise writes (get piece v) 5 else writes) up

/-- The first piece of a class writes what any of them does. -/
def gather (up : ByteArray) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, writes => writes
  | n + 1, k, writes => gather up n (k + 1) (raise writes (get up k) (writes.get! k.toNat))

/-- The code of each slot from `pc` on. `c` is the code of piece `k`, that of the slot before. -/
def paint (piece up writes : ByteArray) : Nat → UInt32 → UInt32 → UInt8 → ByteArray → ByteArray
  | 0, _, _, _, out => out
  | n + 1, pc, k, c, out =>
    let j := get piece pc
    let c := if j == k then c else writes.get! (get up j).toNat
    paint piece up writes n (pc + 1) j c (if c == 0 then out else out.set! pc.toNat c)

/-- The tables of `cut` are changed one by one, so no two of them may be one array. -/
@[noinline] private def scratch (a b c d : Nat) : (ByteArray × ByteArray) × (ByteArray × ByteArray) :=
  ((ElfReloc.zeroByteArray a, ElfReloc.zeroByteArray b), (ElfReloc.zeroByteArray c, ElfReloc.zeroByteArray d))

/-- Codes for the slots of `p`. `callx` says whether it has a `callx`. Nothing is proved about it, so nothing should ever unfold it. -/
@[irreducible] def find (p : PackedIrProg) (callx : Bool) : ByteArray :=
  let n := p.numSlots
  if n == 0 || p.entryPc >= n || n ≥ 2 ^ 31 then .empty else
  let ((b0, b1), (b2, b3)) := scratch (4 * n) (n + 1) (4 * n + 4) (if callx then 4 * n + 8 else 0)
  let ⟨piece, writes, brs, texts, size, nb, nt⟩ := cut p callx n 0 0 0 false 0 0 b0 b1 b2 b3
  let m := size.toNat
  let fuel := 2 * m
  let up := join p n.toUInt32 fuel piece brs nb.toNat 0 (Partition.singles m 0 (ElfReloc.zeroByteArray (4 * m)))
  let (writes, up) := textJoin p n.toUInt32 fuel piece texts nt.toNat 0 writes up
  let up := Partition.flattenU m 0 up
  let writes := gather up m 0 writes
  let e := (get up (get piece p.entryPc.toUInt32)).toNat
  let writes := writes.set! e (writes.get! e + 8)
  paint piece up writes n 0 size 0 (ElfReloc.zeroByteArray n)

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
