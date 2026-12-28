import Trjitt.Ir.FastFrontend

/-!
# The front end in one walk

`verifyRawToPackedExact` decodes the text into slots, and then goes over the slots again to check where control goes and to mark the starts
of blocks. The second walk waits for the first because a branch must not enter the second half of an `lddw`, and only the slots say where one
is. But the text says it too: in a program that decodes, the slots without an instruction are those whose opcode byte is zero. So one walk
(`walk`) does both.

The table supplies the usual one-slot instructions. On success, `walk_right` proves that both original passes
produce exactly the returned slots and leaders. If the walk declines an input, `frontWalk` runs the original
verifier to preserve its first error. The final equality covers every input.
-/

namespace Trjitt.Ir.FastFrontend
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

/-! ## A word for each opcode -/

/-- The bytes of a slot's first word that come from the instruction: a destination unless `a`, a source if `b`, an offset if `c`. -/
def fields (a b c : Bool) : UInt64 :=
  (if a then (0 : UInt64) else 0xFF0000) ||| (if b then (0xFF000000 : UInt64) else 0) ||| (if c then (0xFFFF00000000 : UInt64) else 0)

/-- From the lowest bit on: the slot's tag and second byte; which of the instruction's registers and offset go into the slot; bit 48, whether
    the constant does; bit 49, whether a shift is one of 32 bits; from bit 56 on, what the destination must stay below, and 128 more for a shift by
    a constant. 0: by the decoder. -/
def entryOf (k : UInt32) : UInt64 :=
  let c := k.toUInt8
  if k == 0 then 0 else
  (k >>> 8).toUInt8.toUInt64 ||| ((k >>> 16).toUInt8.toUInt64 <<< 8) |||
    fields (oneOf 0xC00 c) (oneOf 0x9C c) (oneOf 0x4F8 c) ||| (if oneOf 0xC9C c then (0 : UInt64) else 0x1000000000000) |||
    (if c == 9 then (0x2000000000000 : UInt64) else 0) |||
    (if c == 8 || c == 9 then (0x8A00000000000000 : UInt64) else if c == 4 || c == 5 then 0x0B00000000000000 else 0x0A00000000000000)

/-- What the walk reads off a word of the table. -/
def Reads (k : UInt32) (e : UInt64) : Prop :=
  (e = 0 ↔ k = 0) ∧ (k ≠ 0 →
    e &&& (0xFFFF : UInt64) = ((k >>> 8).toUInt8.toUInt64 ||| ((k >>> 16).toUInt8.toUInt64 <<< 8) : UInt64) ∧
    e &&& (0xFFFFFFFF0000 : UInt64) = fields (oneOf 0xC00 k.toUInt8) (oneOf 0x9C k.toUInt8) (oneOf 0x4F8 k.toUInt8) ∧
    ((e >>> 48) &&& (1 : UInt64) == 0) = oneOf 0xC9C k.toUInt8 ∧
    ((e >>> 49) &&& (1 : UInt64) == 0) = (k.toUInt8 != 9) ∧
    e >>> 56 = (if k.toUInt8 == 8 || k.toUInt8 == 9 then 138 else if k.toUInt8 == 4 || k.toUInt8 == 5 then 11 else 10 : UInt64) ∧
    ((k.toUInt8 == 6 || k.toUInt8 == 7 || k.toUInt8 == 10) = true → (10 : UInt8) ≤ (k >>> 8).toUInt8 ∧ (k >>> 8).toUInt8 ≤ (14 : UInt8)))

instance (k : UInt32) (e : UInt64) : Decidable (Reads k e) := by unfold Reads; infer_instance

theorem entry_reads (ver : Version) (opc : UInt8) : Reads (wordClass ver opc) (entryOf (wordClass ver opc)) := by
  cases ver
  · exact u8_all (P := fun o => Reads (wordClass .v0 o) (entryOf (wordClass .v0 o))) (by decide +kernel) opc
  · exact u8_all (P := fun o => Reads (wordClass .v1 o) (entryOf (wordClass .v1 o))) (by decide +kernel) opc
  · exact u8_all (P := fun o => Reads (wordClass .v2 o) (entryOf (wordClass .v2 o))) (by decide +kernel) opc
  · exact u8_all (P := fun o => Reads (wordClass .v3 o) (entryOf (wordClass .v3 o))) (by decide +kernel) opc

/-- The first `n` words of `f`, eight bytes each, in a table of 256. -/
def tableOf (f : UInt8 → UInt64) : Nat → ByteArray
  | 0 => zeroByteArray 2048
  | n + 1 => baWriteU64LE (tableOf f n) (8 * n) (f n.toUInt8)

theorem tableOf_size (f : UInt8 → UInt64) : ∀ n, (tableOf f n).size = 2048
  | 0 => zeroByteArray_size _
  | n + 1 => by rw [tableOf, baWriteU64LE_size, tableOf_size f n]

theorem tableOf_read (f : UInt8 → UInt64) : ∀ n, n ≤ 256 → ∀ i, i < n → baReadU64LE (tableOf f n) (8 * i) = f i.toUInt8
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, hn, i, hi => by
    rw [tableOf]
    by_cases e : i = n
    · subst e
      exact baReadU64LE_write_self _ _ _ (by rw [tableOf_size]; omega)
    · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]
      exact tableOf_read f n (by omega) i (by omega)

attribute [irreducible] tableOf

/-- One table for each version. -/
def tablesOf (n : Nat) : Array ByteArray :=
  #[tableOf (fun o => entryOf (wordClass .v0 o)) n, tableOf (fun o => entryOf (wordClass .v1 o)) n,
    tableOf (fun o => entryOf (wordClass .v2 o)) n, tableOf (fun o => entryOf (wordClass .v3 o)) n]

/-- A closed term, made once and shared by all compiles. -/
def tables : Array ByteArray := tablesOf 256

def table (ver : Version) : ByteArray := tables[ver.ctorIdx]!

private theorem tablesOf_get (ver : Version) (n : Nat) : (tablesOf n)[ver.ctorIdx]! = tableOf (fun o => entryOf (wordClass ver o)) n := by
  cases ver <;> rfl

theorem table_read (ver : Version) (o : UInt8) : baReadU64LE (table ver) (o.toUInt32 <<< 3).toNat = entryOf (wordClass ver o) := by
  rw [u8_all (P := fun o => (o.toUInt32 <<< 3).toNat = 8 * o.toNat) (by decide +kernel) o]
  have h := o.toNat_lt
  have e : o.toNat.toUInt8 = o := UInt8.toNat_inj.mp (Nat.mod_eq_of_lt h)
  unfold table tables
  rw [tablesOf_get, tableOf_read _ 256 (Nat.le_refl _) o.toNat h, e]

/-! ## The words of a slot from the table -/

/-- Registers and constant are in order for the entry `e`. Where a branch goes is asked when it is marked. -/
@[inline] def entryOk (e w : UInt64) : Bool :=
  let lim := e >>> 56
  let dst := (wDst w).toUInt64
  if wSrc w ≤ 10 then
    if dst < lim then
      if lim < 128 then true
      else if dst < 10 then wImm w < (if (e >>> 49) &&& (1 : UInt64) == 0 then (64 : UInt32) else 32) else false
    else false
  else false

@[inline] def entryLo (e w : UInt64) : UInt64 :=
  (e &&& (0xFFFF : UInt64)) ||| (((wDst w).toUInt64 <<< 16 ||| (wSrc w).toUInt64 <<< 24 ||| (wOff w).toUInt16.toUInt64 <<< 32) &&& (e &&& (0xFFFFFFFF0000 : UInt64)))

@[inline] def entryHi (e w : UInt64) : UInt64 := if (e >>> 48) &&& (1 : UInt64) == 0 then 0 else (wImm w).toUInt64

private theorem or_and (a b c m : UInt64) : (a ||| b ||| c) &&& m = (a &&& m) ||| (b &&& m) ||| (c &&& m) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private theorem off_and (o : UInt16) (m : UInt64) (h : m >>> 32 = 0xFFFF ∨ m >>> 32 = 0) :
    (o.toUInt64 <<< 32) &&& m = if m >>> 32 = 0 then (0 : UInt64) else o.toUInt64 <<< 32 := by
  have key : (o.toUInt64 <<< 32) &&& m = (o.toUInt64 &&& (m >>> 32)) <<< 32 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : ((32 : UInt64).toBitVec % 64).toNat = 32 := by decide
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
      e, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h32 : i < 32
    · simp [h32]
    · have e2 : 32 + (i - 32) = i := by omega
      simp [h32, hi, e2]
  rw [key]
  rcases h with h | h
  · have e : o.toUInt64 &&& (0xFFFF : UInt64) = o.toUInt64 := by
      apply UInt64.toNat_inj.mp
      have hm : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
      rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, UInt16.toNat_toUInt64]
      exact Nat.mod_eq_of_lt o.toNat_lt
    rw [h, e]
    exact (ite_eq_right (by decide)).symm
  · rw [h, ite_eq_left rfl]
    simp

private theorem dst_and (a b c : Bool) (d : UInt8) : (d.toUInt64 <<< 16) &&& fields a b c = if a then (0 : UInt64) else d.toUInt64 <<< 16 :=
  u8_all (P := fun d => ∀ a b c, (d.toUInt64 <<< 16) &&& fields a b c = if a then (0 : UInt64) else d.toUInt64 <<< 16) (by decide +kernel) d a b c

private theorem src_and (a b c : Bool) (s : UInt8) : (s.toUInt64 <<< 24) &&& fields a b c = if b then s.toUInt64 <<< 24 else (0 : UInt64) :=
  u8_all (P := fun s => ∀ a b c, (s.toUInt64 <<< 24) &&& fields a b c = if b then s.toUInt64 <<< 24 else (0 : UInt64)) (by decide +kernel) s a b c

private theorem offset_and (a b c : Bool) (o : UInt16) : (o.toUInt64 <<< 32) &&& fields a b c = if c then o.toUInt64 <<< 32 else (0 : UInt64) := by
  have h : fields a b c >>> 32 = if c then (0xFFFF : UInt64) else 0 := by revert a b c; decide
  rw [off_and o _ (by rw [h]; cases c <;> decide), h]
  cases c <;> rfl

theorem entryLo_eq {k : UInt32} {e : UInt64} (h : Reads k e) (hk : k ≠ 0) (w : UInt64) :
    entryLo e w = wordLo k (wDst w) (wSrc w) (wOff w) := by
  obtain ⟨-, h⟩ := h
  obtain ⟨h1, h2, -⟩ := h hk
  unfold entryLo wordLo IrOpView.packLo
  dsimp only
  rw [h1, h2, or_and, dst_and, src_and, offset_and]
  have z : ∀ x : UInt64, x ||| 0 = x := fun x => by simp
  have z0 : ∀ x : UInt64, 0 ||| x = x := fun x => by simp
  have z1 : (0 : UInt8).toUInt64 <<< 16 = 0 := by decide
  have z2 : (0 : UInt8).toUInt64 <<< 24 = 0 := by decide
  have z3 : (0 : UInt16).toUInt64 <<< 32 = 0 := by decide
  have z4 : (0 : UInt16).toUInt64 <<< 48 = 0 := by decide
  cases oneOf 0xC00 k.toUInt8 <;> cases oneOf 0x9C k.toUInt8 <;> cases oneOf 0x4F8 k.toUInt8 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, z1, z2, z3, z4, z, z0, UInt64.or_assoc]

theorem entryHi_eq {k : UInt32} {e : UInt64} (h : Reads k e) (hk : k ≠ 0) (w : UInt64) : entryHi e w = wordHi k (wImm w) := by
  obtain ⟨-, -, h3, -⟩ := h.2 hk
  unfold entryHi wordHi IrOpView.packHi
  rw [h3]
  split
  · rfl
  · simp

theorem entryOk_ne {e w : UInt64} (ok : entryOk e w = true) : e ≠ 0 := by
  intro h
  subst h
  unfold entryOk at ok
  have : ¬ (wDst w).toUInt64 < (0 : UInt64) >>> 56 := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  simp only [this, ↓reduceIte, ite_self, Bool.false_eq_true] at ok

/-- What `entryOk` leaves open is where a branch goes. -/
theorem entryOk_word {k : UInt32} {e : UInt64} (h : Reads k e) {w : UInt64} (ok : entryOk e w = true) (n pc : Nat)
    (hj : (k.toUInt8 == 6 || k.toUInt8 == 7 || k.toUInt8 == 10) = true → 0 ≤ (pc : Int) + 1 + (wOff w).toInt ∧ (pc : Int) + 1 + (wOff w).toInt < n) :
    k ≠ 0 ∧ wordOk k.toUInt8 n pc (wDst w) (wSrc w) (wOff w) (wImm w) = true := by
  have hk : k ≠ 0 := fun hk => entryOk_ne ok (h.1.mpr hk)
  obtain ⟨-, -, -, h4, h5, -⟩ := h.2 hk
  refine ⟨hk, ?_⟩
  unfold entryOk at ok
  dsimp only at ok
  rw [h4] at ok
  generalize e >>> 56 = L at ok h5
  unfold wordOk
  generalize k.toUInt8 = c at *
  generalize wDst w = d at *
  generalize wImm w = imm at *
  have hs : wSrc w ≤ 10 := Decidable.byContradiction fun h => by rw [ite_eq_right h] at ok; cases ok
  rw [ite_eq_left hs] at ok
  have hd : d.toUInt64 < L := Decidable.byContradiction fun h => by rw [ite_eq_right h] at ok; cases ok
  rw [ite_eq_left hd] at ok
  have shifts : (c == 8 || c == 9) = true → d < 10 ∧ imm < (if (c != 9) = true then (64 : UInt32) else 32) := fun hc => by
    rw [h5, hc, ite_eq_left rfl, ite_eq_right (by decide)] at ok
    have h10 : d.toUInt64 < 10 := Decidable.byContradiction fun h => by rw [ite_eq_right h] at ok; cases ok
    rw [ite_eq_left h10] at ok
    exact ⟨u8_all (P := fun d => d.toUInt64 < 10 → d < 10) (by decide +kernel) d h10, of_decide_eq_true ok⟩
  have dst : (decide (d ≤ 9) || (d == 10 && (c == 4 || c == 5))) = true := by
    rw [h5] at hd
    cases h89 : (c == 8 || c == 9)
    · rw [h89] at hd
      cases hc : (c == 4 || c == 5)
      · rw [hc] at hd
        exact u8_all (P := fun d => d.toUInt64 < 10 → (decide (d ≤ 9) || (d == 10 && false)) = true) (by decide +kernel) d hd
      · rw [hc] at hd
        exact u8_all (P := fun d => d.toUInt64 < 11 → (decide (d ≤ 9) || (d == 10 && true)) = true) (by decide +kernel) d hd
    · have := u8_all (P := fun d => d < 10 → decide (d ≤ 9) = true) (by decide +kernel) d (shifts h89).1
      rw [this, Bool.true_or]
  have sh8 : (c != 8 || decide (imm < 64)) = true := by
    by_cases hc : c = 8
    · subst hc
      have := (shifts (by decide)).2
      rw [ite_eq_left (by decide)] at this
      simp [this]
    · simp [hc]
  have sh9 : (c != 9 || decide (imm < 32)) = true := by
    by_cases hc : c = 9
    · subst hc
      have := (shifts (by decide)).2
      rw [ite_eq_right (by decide)] at this
      simp [this]
    · simp [hc]
  have jump : ((c != 6 && c != 7 && c != 10) || (let t : Int := (pc : Int) + 1 + (wOff w).toInt; !(t < 0 || t ≥ n))) = true := by
    cases hc : (c == 6 || c == 7 || c == 10)
    · have : (c != 6 && c != 7 && c != 10) = true := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
        simp [hc.1.1, hc.1.2, hc.2]
      rw [this, Bool.true_or]
    · obtain ⟨j1, j2⟩ := hj hc
      have : (!(decide ((pc : Int) + 1 + (wOff w).toInt < 0) || decide ((pc : Int) + 1 + (wOff w).toInt ≥ n))) = true := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      dsimp only
      rw [this, Bool.or_true]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true hs, dst⟩, sh8⟩, sh9⟩, jump⟩

/-! ## The walk -/

/-- Where a branch goes, modulo `2^32`: in front of the text is far behind its end. -/
@[inline] def branchTo (pc : UInt32) (off : Int16) : UInt32 := pc + 1 + off.toInt32.toUInt32

/-- Goes on with the leaders that the slot `lo`, `hi` at `pc` adds, if control may go where it says. -/
@[inline] def markThen {α : Type} (text : ByteArray) (perm : Bool) (n pc : UInt32) (lo hi : UInt64) (bits : ByteArray)
    (k : ByteArray → Option α) : Option α :=
  let tag := IrOpView.byte0 lo
  if tag - 10 ≥ 9 then k bits
  else if tag ≥ 16 then k (if pc + 1 < n then setU32 bits (pc + 1) else bits)
  else
    let tgt := if tag == 15 then IrOpView.word0 hi else branchTo pc (Int16.ofUInt16 (IrOpView.half2 lo))
    if tgt < n then
      if (baReadU64LE text (tgt <<< 3).toNat).toUInt8 != 0 then
        let bits := setU32 bits tgt
        k (if pc + 1 < n then setU32 bits (pc + 1) else bits)
      else none
    else if tag == 15 && perm then k (if pc + 1 < n then setU32 bits (pc + 1) else bits) else none

@[inline] def putSlot (slots : ByteArray) (pc : UInt32) (lo hi : UInt64) : ByteArray :=
  let p := pc <<< 4
  baWriteU64LE (baWriteU64LE slots p.toNat lo) (p + 8).toNat hi

/-- An instruction of one slot that is not in the table, by the decoder. -/
@[noinline] def rareSlot (ver : Version) (text : ByteArray) (n pc : Nat) (perm : Bool) : Option (UInt64 × UInt64) :=
  match readRawWord text pc with
  | none => none
  | some w =>
    match decodeAtWithMode ver text pc perm with
    | .error _ => none
    | .ok insn =>
      match checkRegistersRaw ver pc w insn with
      | .error _ => none
      | .ok () =>
        match checkInsnStaticWithMode ver pc n insn perm with
        | .error _ => none
        | .ok () => if insn.slots == 1 then some (IrOpView.ofInsn insn).encodeSlot else none

/-- `callOk` in 32 bits: a target in front of the text is far behind its end. -/
@[inline] def callFast (ver : Version) (n pc : UInt32) (w : UInt64) : Bool :=
  w.toUInt32.toUInt8 == 0x85 && (!ver.staticSyscalls || wSrc w ≤ 1) && wSrc w ≤ 10 && wDst w ≤ 9 && (wSrc w != 1 || pc + 1 + wImm w < n)

/-- Slots and leaders from `pc` on, or nothing. -/
def walk (ver : Version) (tab text : ByteArray) (perm : Bool) (n pc : UInt32) (slots bits : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : pc < n then
    let w := baReadU64LE text (pc <<< 3).toNat
    let opc := w.toUInt32.toUInt8
    let e := baReadU64LE tab (opc.toUInt32 <<< 3).toNat
    if entryOk e w then
      let lo := entryLo e w
      let hi := entryHi e w
      markThen text perm n pc lo hi bits fun bits => walk ver tab text perm n (pc + 1) (putSlot slots pc lo hi) bits
    else if callFast ver n pc w then
      let near := wSrc w == 1
      let lo := IrOpView.packLo (if near then 15 else 16) 0 0 0 0 0
      let hi := IrOpView.packHi (if near then pc + 1 + wImm w else wImm w) 0
      markThen text perm n pc lo hi bits fun bits => walk ver tab text perm n (pc + 1) (putSlot slots pc lo hi) bits
    else if wideOk ver text pc.toNat w (wordAt text (pc.toNat + 1)) then
      let lo := IrOpView.packLo 6 0 (wDst w) 0 0 0
      let hi := (wImm w).toUInt64 ||| ((wImm (wordAt text (pc.toNat + 1))).toUInt64 <<< 32)
      if h2 : pc + 1 < n then walk ver tab text perm n (pc + 1 + 1) (putSlot slots pc lo hi) bits else none
    else
      match rareSlot ver text n.toNat pc.toNat perm with
      | none => none
      | some (lo, hi) =>
        markThen text perm n pc lo hi bits fun bits => walk ver tab text perm n (pc + 1) (putSlot slots pc lo hi) bits
  else some (slots, bits)
termination_by n.toNat - pc.toNat
decreasing_by
  all_goals first
    | exact next_lt h
    | exact Nat.lt_trans (next_lt h2) (next_lt h)

/-! ## What it returns -/

/-- The checks let the instruction at `pc` pass, and it is written as `lo`, `hi`. -/
private def StepIs (ver : Version) (text : ByteArray) (n pc : Nat) (perm : Bool) (lo hi : UInt64) (len : Nat) : Prop :=
  ∃ w i, readRawWord text pc = some w ∧ decodeAtWithMode ver text pc perm = .ok i ∧ i.slots = len ∧ checkRegistersRaw ver pc w i = .ok () ∧
    checkInsnStaticWithMode ver pc n i perm = .ok () ∧ (IrOpView.ofInsn i).encodeSlot = (lo, hi)

private theorem StepIs.tag {ver : Version} {text : ByteArray} {n pc : Nat} {perm : Bool} {lo hi : UInt64} {len : Nat}
    (s : StepIs ver text n pc perm lo hi len) : IrOpView.byte0 lo ≠ 0 := by
  obtain ⟨w, i, -, -, -, -, -, h⟩ := s
  have := ofInsn_tag_ne_zero i
  rwa [h] at this

private theorem StepIs.decode {ver : Version} {text : ByteArray} {n pc : Nat} {perm : Bool} {lo hi : UInt64} {len : Nat}
    (s : StepIs ver text n pc perm lo hi len) (hpc : pc < n) (slots : ByteArray) :
    verifyRawDecodeLoop ver text n pc slots perm =
      verifyRawDecodeLoop ver text n (pc + len) (writeU64LE (writeU64LE slots (16 * pc) lo) (16 * pc + 8) hi) perm := by
  obtain ⟨w, i, h1, h2, h3, h4, h5, h6⟩ := s
  rw [verifyRawDecodeLoop, dite_eq_left hpc, h2]
  dsimp only
  rw [h1]
  dsimp only
  rw [h4]
  dsimp only
  rw [h5]
  dsimp only
  rw [h6, h3]

private theorem rareSlot_step {ver : Version} {text : ByteArray} {n pc : Nat} {perm : Bool} {lo hi : UInt64}
    (h : rareSlot ver text n pc perm = some (lo, hi)) : StepIs ver text n pc perm lo hi 1 := by
  unfold rareSlot at h
  cases h1 : readRawWord text pc with
  | none => rw [h1] at h; cases h
  | some w =>
    rw [h1] at h; dsimp only at h
    cases h2 : decodeAtWithMode ver text pc perm with
    | error => rw [h2] at h; cases h
    | ok i =>
      rw [h2] at h; dsimp only at h
      cases h3 : checkRegistersRaw ver pc w i with
      | error => rw [h3] at h; cases h
      | ok u =>
        cases u; rw [h3] at h; dsimp only at h
        cases h4 : checkInsnStaticWithMode ver pc n i perm with
        | error => rw [h4] at h; cases h
        | ok u =>
          cases u; rw [h4] at h; dsimp only at h
          split at h
          · rename_i h5
            exact ⟨w, i, h1, h2, beq_iff_eq.mp h5, h3, h4, Option.some.inj h⟩
          · cases h

/-- The rest of the decoding leaves what is in front of it, and the size. -/
private theorem decode_keeps (ver : Version) (text : ByteArray) (n : Nat) (perm : Bool) : ∀ rem pc slots S, n - pc = rem →
    verifyRawDecodeLoop ver text n pc slots perm = .ok S →
    S.size = slots.size ∧ ∀ j, j + 8 ≤ 16 * pc → readU64LE S j = readU64LE slots j := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc slots S hrem h
    rw [verifyRawDecodeLoop] at h
    split at h
    · rename_i hpc
      split at h
      · cases h
      · rename_i i _
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · have pos := i.slots_pos
              obtain ⟨h1, h2⟩ := ih (n - (pc + i.slots)) (by omega) (pc + i.slots) _ S rfl h
              refine ⟨by rw [h1, writeU64LE_size, writeU64LE_size], fun j hj => ?_⟩
              rw [h2 j (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega)]
    · cases h
      exact ⟨rfl, fun _ _ => rfl⟩

private theorem shl3 {pc : UInt32} (h : pc.toNat < 2 ^ 27) : (pc <<< 3).toNat = pc.toNat * 8 := by
  rw [UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem put_eq {slots : ByteArray} {n pc : UInt32} (hn : n.toNat < 2 ^ 27) (hpc : pc.toNat < n.toNat) (hsz : slots.size = 16 * n.toNat) (lo hi : UInt64) :
    putSlot slots pc lo hi = writeU64LE (writeU64LE slots (16 * pc.toNat) lo) (16 * pc.toNat + 8) hi := by
  unfold putSlot
  dsimp only
  have p := u32_shl4_toNat (pc := pc) (by omega)
  rw [u32_add_toNat (by rw [p]; show 16 * pc.toNat + 8 < 2 ^ 32; omega), p, show (8 : UInt32).toNat = 8 from rfl, writeU64LE_eq_fast]
  unfold writeU64LEFast
  rw [ite_eq_left (by omega : 16 * pc.toNat + 8 ≤ slots.size), ite_eq_left (by rw [baWriteU64LE_size]; omega)]

/-- The opcode byte of the text at `q`. -/
private def opcAt (text : ByteArray) (q : Nat) : UInt8 := (wordAt text q).toUInt8

/-- Where the text has an opcode, the slab has an instruction. -/
private def Filled (text S : ByteArray) (n : Nat) : Prop := ∀ q, q < n → opcAt text q ≠ 0 → IrOpView.byte0 (readU64LE S (16 * q)) ≠ 0

private theorem branchTo_lt {pc n : UInt32} (hn : n.toNat < 2 ^ 27) (hpc : pc.toNat < n.toNat) {o : Int16} (h : branchTo pc o < n) :
    0 ≤ (pc.toNat : Int) + 1 + o.toInt ∧ (pc.toNat : Int) + 1 + o.toInt < n.toNat ∧ (branchTo pc o).toNat = jumpTargetPc pc.toNat o := by
  have h1 := o.toInt_lt
  have h2 := o.le_toInt
  have h3 : (o.toInt32.toUInt32.toNat : Int) = o.toInt % 2 ^ 32 := by
    show (o.toInt32.toBitVec.toNat : Int) = _
    rw [← Int16.toInt_toInt32 o, Int32.toInt, BitVec.toInt_eq_toNat_cond]
    have := o.toInt32.toBitVec.isLt
    split <;> omega
  have h4 : (branchTo pc o).toNat = (pc.toNat + 1 + o.toInt32.toUInt32.toNat) % 2 ^ 32 := by
    unfold branchTo
    rw [UInt32.toNat_add, u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)]; rfl
  have h := UInt32.lt_iff_toNat_lt.mp h
  unfold jumpTargetPc
  omega

private theorem marked {n S pc} {tgt : Nat} (hS : S.size = 16 * n) (ht : tgt < n) (hf : IrOpView.byte0 (readU64LE S (16 * tgt)) ≠ 0) :
    rawCheckTgtExact n S pc tgt = .ok () := by
  unfold rawCheckTgtExact rawSlotEmptyExact
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega : 16 * tgt + 16 ≤ S.size), beq_eq_false_iff_ne.mpr hf]; rfl

/-- If the walk goes on, it goes on with the leaders that the second walk would have there. -/
private theorem markThen_some {α : Type} {text : ByteArray} {perm : Bool} {n pc : UInt32} {lo hi : UInt64} {bits : ByteArray} {k : ByteArray → Option α} {r : α}
    (hn : n.toNat < 2 ^ 27) (hpc : pc.toNat < n.toNat) (ht : text.size = 8 * n.toNat) (h : markThen text perm n pc lo hi bits k = some r) :
    ∃ bits', k bits' = some r ∧
      (10 ≤ IrOpView.byte0 lo ∧ IrOpView.byte0 lo ≤ 14 → 0 ≤ (pc.toNat : Int) + 1 + (Int16.ofUInt16 (IrOpView.half2 lo)).toInt ∧
        (pc.toNat : Int) + 1 + (Int16.ofUInt16 (IrOpView.half2 lo)).toInt < n.toNat) ∧
      ∀ S nb, S.size = 16 * n.toNat → readU64LE S (16 * pc.toNat) = lo → readU64LE S (16 * pc.toNat + 8) = hi → Filled text S n.toNat →
        verifyRawMarkLeadersStepExact n.toNat S perm pc.toNat ⟨nb, bits⟩ = .ok ⟨nb, bits'⟩ := by
  have hi1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
  have hnext : ∀ (nb : Nat) (b : ByteArray), (⟨nb, if pc + 1 < n then setU32 b (pc + 1) else b⟩ : BitSet) =
      if pc.toNat + 1 < n.toNat then (⟨nb, b⟩ : BitSet).set (pc.toNat + 1) else ⟨nb, b⟩ := fun nb b => by
    have : (pc + 1 < n) = (pc.toNat + 1 < n.toNat) := by rw [UInt32.lt_iff_toNat_lt, hi1]
    simp only [this]
    split
    · rw [setU32_eq, hi1]
    · rfl
  have hc : ∀ S bs, verifyRawMarkLeadersStepExact n.toNat S perm pc.toNat bs = markControl n.toNat S perm pc.toNat bs := fun S bs => by rw [markControl_eq]
  -- a target in order
  have target : ∀ {tgt : UInt32} {S : ByteArray}, tgt < n → ((baReadU64LE text (tgt <<< 3).toNat).toUInt8 != 0) = true → S.size = 16 * n.toNat →
      Filled text S n.toNat → rawCheckTgtExact n.toNat S pc.toNat tgt.toNat = .ok () := fun {tgt S} h1 h2 hS hF => by
    have h1 := UInt32.lt_iff_toNat_lt.mp h1
    refine marked hS h1 (hF tgt.toNat h1 ?_)
    unfold opcAt wordAt
    rw [ite_eq_left (by omega), ← shl3 (by omega)]
    exact bne_iff_ne.mp h2
  unfold markThen at h
  dsimp only at h
  split at h
  · -- control goes on
    rename_i hg
    refine ⟨bits, h, fun hb => ?_, fun S nb hS hlo _ _ => ?_⟩
    · exact absurd hb (u8_all (P := fun t => t - 10 ≥ 9 → ¬ (10 ≤ t ∧ t ≤ 14)) (by decide +kernel) _ hg)
    · refine markStep_plain _ _ _ _ _ ?_
      unfold goesOn
      rw [ite_eq_left (by omega), hlo]
      exact u8_all (P := fun t => t - 10 ≥ 9 → (decide (t < 10) || decide (18 < t)) = true) (by decide +kernel) _ hg
  · rename_i hg
    split at h
    · -- it ends here: a system call, an indirect one, the exit
      rename_i h16
      refine ⟨_, h, fun hb => ?_, fun S nb hS hlo _ _ => ?_⟩
      · exact absurd hb (u8_all (P := fun t => t ≥ 16 → ¬ (10 ≤ t ∧ t ≤ 14)) (by decide +kernel) _ h16)
      · rw [hc]; unfold markControl
        dsimp only
        rw [ite_eq_left (by omega), hlo, hnext]
        have := u8_all (P := fun t => ¬ t - 10 ≥ 9 → t ≥ 16 → t = 16 ∨ t = 17 ∨ t = 18) (by decide +kernel) _ hg h16
        rcases this with e | e | e <;> rw [e] <;> rfl
    · rename_i h16
      have cases6 := u8_all (P := fun t => ¬ t - 10 ≥ 9 → ¬ t ≥ 16 → (t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14) ∨ t = 15) (by decide +kernel) _ hg h16
      rcases cases6 with br | call
      · -- a branch
        have e15 : (IrOpView.byte0 lo == 15) = false := by rcases br with e | e | e | e | e <;> rw [e] <;> rfl
        simp only [e15, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
        split at h
        · rename_i hlt
          obtain ⟨b1, b2, b3⟩ := branchTo_lt hn hpc hlt
          split at h
          · rename_i hop
            refine ⟨_, h, fun _ => ⟨b1, b2⟩, fun S nb hS hlo _ hF => ?_⟩
            have ok := target hlt hop hS hF
            rw [b3] at ok
            rw [hc]; unfold markControl
            dsimp only
            rw [ite_eq_left (by omega), hlo, hnext, setU32_eq, b3]
            rcases br with e | e | e | e | e <;> rw [e] <;> ((try dsimp only); rw [ok]; rfl)
          · cases h
        · cases h
      · -- a call
        have nb14 : ¬ (10 ≤ IrOpView.byte0 lo ∧ IrOpView.byte0 lo ≤ 14) := by rw [call]; decide
        simp only [call, beq_self_eq_true, ↓reduceIte, Bool.true_and] at h
        split at h
        · rename_i hlt
          have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
          split at h
          · rename_i hop
            refine ⟨_, h, fun hb => absurd hb nb14, fun S nb hS hlo hhi hF => ?_⟩
            have ok := target hlt hop hS hF
            rw [hc]; unfold markControl
            dsimp only
            rw [ite_eq_left (by omega), hlo, hhi, hnext, setU32_eq, call]
            try dsimp only
            rw [decide_eq_false (by omega : ¬ (IrOpView.word0 hi).toNat ≥ n.toNat), Bool.and_false, ite_eq_right Bool.false_ne_true, ok]
            rfl
          · cases h
        · rename_i hlt
          have hlt' : (IrOpView.word0 hi).toNat ≥ n.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hlt)
          split at h
          · rename_i hp
            refine ⟨_, h, fun hb => absurd hb nb14, fun S nb hS hlo hhi _ => ?_⟩
            rw [hc]; unfold markControl
            dsimp only
            rw [ite_eq_left (by omega), hlo, hhi, hnext, call]
            try dsimp only
            rw [hp, decide_eq_true hlt', Bool.true_and, ite_eq_left rfl]
            rfl
          · cases h

private theorem callFast_ok {ver : Version} {text : ByteArray} {n pc : UInt32} (hn : n.toNat < 2 ^ 27) (hpc : pc.toNat < n.toNat) (ht : text.size = 8 * n.toNat)
    {w : UInt64} (h : callFast ver n pc w = true) :
    callOk ver text n.toNat pc.toNat w = true ∧
      (if wSrc w == 1 then (callTo pc.toNat w).toNat.toUInt32 else wImm w) = if wSrc w == 1 then pc + 1 + wImm w else wImm w := by
  unfold callFast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have small : ver.staticSyscalls = false ∨ wSrc w = 0 ∨ wSrc w = 1 := by
    rcases h2 with h2 | h2
    · exact .inl (by simpa using h2)
    · exact .inr (u8_all (P := fun s => s ≤ 1 → s = 0 ∨ s = 1) (by decide +kernel) _ h2)
  have hv : (!ver.staticSyscalls || wSrc w == 0 || wSrc w == 1) = true := by rcases small with e | e | e <;> simp [e]
  unfold callOk
  by_cases e : wSrc w = 1
  · have h5 := h5.resolve_left (fun h => h e)
    have h5 := UInt32.lt_iff_toNat_lt.mp h5
    have hi : ((Int32.ofUInt32 (wImm w)).toInt : Int) = if 2 * (wImm w).toNat < 2 ^ 32 then ((wImm w).toNat : Int) else ((wImm w).toNat : Int) - (2 ^ 32 : Nat) :=
      BitVec.toInt_eq_toNat_cond (wImm w).toBitVec
    have hb := (wImm w).toNat_lt
    have hs : (pc + 1 + wImm w).toNat = (pc.toNat + 1 + (wImm w).toNat) % 2 ^ 32 := by
      rw [UInt32.toNat_add, u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)]; rfl
    have hc : callTo pc.toNat w = ((pc + 1 + wImm w).toNat : Int) := by
      unfold callTo
      rw [hi, hs]
      rw [hs] at h5
      split <;> omega
    rw [hc]
    refine ⟨?_, ?_⟩
    · have r1 : (!(decide (((pc + 1 + wImm w).toNat : Int) < 0) || decide (((pc + 1 + wImm w).toNat : Int) ≥ ((text.size / 8 : Nat) : Int)))) = true := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      have r2 : decide ((((pc + 1 + wImm w).toNat : Int)).toNat < n.toNat) = true := decide_eq_true (by omega)
      rw [r1, r2, h1, hv, decide_eq_true h3, decide_eq_true h4]
      simp
    · simp only [e, beq_self_eq_true, ↓reduceIte]
      apply UInt32.toNat_inj.mp
      show ((pc + 1 + wImm w).toNat : Int).toNat % 2 ^ 32 = _
      have := (pc + 1 + wImm w).toNat_lt
      omega
  · have e' : (wSrc w == 1) = false := beq_eq_false_iff_ne.mpr e
    have hn' : (wSrc w != 1) = true := bne_iff_ne.mpr e
    refine ⟨?_, by simp only [e', Bool.false_eq_true, ↓reduceIte]⟩
    rw [h1, hv, decide_eq_true h3, decide_eq_true h4, hn']
    simp

/-- What is to be shown of the walk from `pc` on. -/
private def Right (ver : Version) (text : ByteArray) (perm : Bool) (n pc : Nat) (slots bits S B : ByteArray) : Prop :=
  verifyRawDecodeLoop ver text n pc slots perm = .ok S ∧
  (∀ q, pc ≤ q → q < n → opcAt text q ≠ 0 → IrOpView.byte0 (readU64LE S (16 * q)) ≠ 0) ∧
  ∀ nb, Filled text S n → verifyRawMarkLeadersLoopExact n S perm (n - pc) pc ⟨nb, bits⟩ = .ok ⟨nb, B⟩

private theorem mark_succ {n : Nat} {S : ByteArray} {perm : Bool} {pc : Nat} {bs bs' : BitSet} (hpc : pc < n)
    (h : verifyRawMarkLeadersStepExact n S perm pc bs = .ok bs') :
    verifyRawMarkLeadersLoopExact n S perm (n - pc) pc bs = verifyRawMarkLeadersLoopExact n S perm (n - (pc + 1)) (pc + 1) bs' := by
  rw [show n - pc = (n - (pc + 1)) + 1 by omega]
  conv => lhs; unfold verifyRawMarkLeadersLoopExact
  rw [h]

/-- One slot, whichever way its words were found. -/
private theorem right_one {ver : Version} {text : ByteArray} {perm : Bool} {n pc : UInt32} {slots bits bits' S B : ByteArray} {lo hi : UInt64}
    (hpc : pc.toNat < n.toNat) (hsz : slots.size = 16 * n.toNat)
    (step : StepIs ver text n.toNat pc.toNat perm lo hi 1)
    (mark : ∀ S nb, S.size = 16 * n.toNat → readU64LE S (16 * pc.toNat) = lo → readU64LE S (16 * pc.toNat + 8) = hi → Filled text S n.toNat →
        verifyRawMarkLeadersStepExact n.toNat S perm pc.toNat ⟨nb, bits⟩ = .ok ⟨nb, bits'⟩)
    (rest : Right ver text perm n.toNat (pc.toNat + 1) (writeU64LE (writeU64LE slots (16 * pc.toNat) lo) (16 * pc.toNat + 8) hi) bits' S B) :
    Right ver text perm n.toNat pc.toNat slots bits S B := by
  obtain ⟨r1, r2, r3⟩ := rest
  obtain ⟨k1, k2⟩ := decode_keeps ver text n.toNat perm _ _ _ _ rfl r1
  have s1 : S.size = 16 * n.toNat := by rw [k1, writeU64LE_size, writeU64LE_size, hsz]
  have hlo : readU64LE S (16 * pc.toNat) = lo := by
    rw [k2 _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_self _ _ _ (by omega)]
  have hhi : readU64LE S (16 * pc.toNat + 8) = hi := by
    rw [k2 _ (by omega), readU64LE_writeU64LE_self _ _ _ (by rw [writeU64LE_size]; omega)]
  refine ⟨by rw [step.decode hpc]; exact r1, fun q h1 h2 h3 => ?_, fun nb hF => ?_⟩
  · by_cases e : q = pc.toNat
    · rw [e, hlo]; exact step.tag
    · exact r2 q (by omega) h2 h3
  · rw [mark_succ hpc (mark S nb s1 hlo hhi hF)]
    exact r3 nb hF

private theorem goesOn_of {S : ByteArray} {i : Nat} {x : UInt64} (hS : 16 * i + 16 ≤ S.size) (h : readU64LE S (16 * i) = x) (hx : IrOpView.byte0 x < 10) :
    goesOn S i = true := by
  unfold goesOn
  rw [ite_eq_left hS, h]
  simp [hx]

/-- An `lddw`: two slots, and nothing is marked. -/
private theorem right_two {ver : Version} {text : ByteArray} {perm : Bool} {n pc : UInt32} {slots bits S B : ByteArray} {lo hi : UInt64}
    (hpc : pc.toNat + 1 < n.toNat) (hsz : slots.size = 16 * n.toNat) (zero : readU64LE slots (16 * (pc.toNat + 1)) = 0)
    (step : StepIs ver text n.toNat pc.toNat perm lo hi 2) (hlo10 : IrOpView.byte0 lo < 10) (hop : opcAt text (pc.toNat + 1) = 0)
    (rest : Right ver text perm n.toNat (pc.toNat + 1 + 1) (writeU64LE (writeU64LE slots (16 * pc.toNat) lo) (16 * pc.toNat + 8) hi) bits S B) :
    Right ver text perm n.toNat pc.toNat slots bits S B := by
  obtain ⟨r1, r2, r3⟩ := rest
  obtain ⟨k1, k2⟩ := decode_keeps ver text n.toNat perm _ _ _ _ rfl r1
  have s1 : S.size = 16 * n.toNat := by rw [k1, writeU64LE_size, writeU64LE_size, hsz]
  have hlo : readU64LE S (16 * pc.toNat) = lo := by
    rw [k2 _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_self _ _ _ (by omega)]
  have h0 : readU64LE S (16 * (pc.toNat + 1)) = 0 := by
    rw [k2 _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), zero]
  refine ⟨by rw [step.decode (by omega)]; exact r1, fun q h1 h2 h3 => ?_, fun nb hF => ?_⟩
  · by_cases e : q = pc.toNat
    · rw [e, hlo]; exact step.tag
    · by_cases e1 : q = pc.toNat + 1
      · rw [e1] at h3; exact absurd hop h3
      · exact r2 q (by omega) h2 h3
  · rw [mark_succ (by omega) (markStep_plain _ _ _ _ _ (goesOn_of (by omega) hlo hlo10)),
      mark_succ hpc (markStep_plain _ _ _ _ _ (goesOn_of (by omega) h0 (by decide)))]
    exact r3 nb hF

theorem walk_right {ver : Version} {text : ByteArray} {perm : Bool} {n : UInt32} (hn : n.toNat < 2 ^ 27) (ht : text.size = 8 * n.toNat) :
    ∀ rem pc slots bits S B, n.toNat - pc.toNat = rem → slots.size = 16 * n.toNat →
      (∀ q, pc.toNat ≤ q → q < n.toNat → readU64LE slots (16 * q) = 0) →
      walk ver (table ver) text perm n pc slots bits = some (S, B) → Right ver text perm n.toNat pc.toNat slots bits S B := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc slots bits S B hrem hsz zero h
    rw [walk] at h
    split at h
    · rename_i hlt
      have hpc := UInt32.lt_iff_toNat_lt.mp hlt
      have hp1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
      have hw : baReadU64LE text (pc <<< 3).toNat = wordAt text pc.toNat := by
        unfold wordAt
        rw [ite_eq_left (by omega), shl3 (by omega)]
      have hz : pc.toNat * 8 + 8 ≤ text.size := by omega
      -- the slot at `pc` is written, and the rest is as in the induction
      have next : ∀ {lo hi bits'}, StepIs ver text n.toNat pc.toNat perm lo hi 1 →
          (∀ S nb, S.size = 16 * n.toNat → readU64LE S (16 * pc.toNat) = lo → readU64LE S (16 * pc.toNat + 8) = hi → Filled text S n.toNat →
            verifyRawMarkLeadersStepExact n.toNat S perm pc.toNat ⟨nb, bits⟩ = .ok ⟨nb, bits'⟩) →
          walk ver (table ver) text perm n (pc + 1) (putSlot slots pc lo hi) bits' = some (S, B) →
          Right ver text perm n.toNat pc.toNat slots bits S B := fun {lo hi bits'} step mark h => by
        have e := put_eq hn hpc hsz lo hi
        have := ih (n.toNat - (pc + 1).toNat) (by omega) (pc + 1) _ _ S B rfl (by rw [e, writeU64LE_size, writeU64LE_size, hsz])
          (fun q h1 h2 => by
            rw [e, readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega)]
            exact zero q (by omega) h2) h
        rw [hp1, e] at this
        exact right_one hpc hsz step mark this
      dsimp only at h
      rw [hw, table_read] at h
      generalize hwd : wordAt text pc.toNat = w at h
      have hr := read_words hz
      rw [hwd] at hr
      split at h
      · -- from the table
        rename_i ok
        have reads := entry_reads ver w.toUInt32.toUInt8
        have hk : wordClass ver w.toUInt32.toUInt8 ≠ 0 := fun hk => entryOk_ne ok (reads.1.mpr hk)
        obtain ⟨bits', h1, h2, h3⟩ := markThen_some hn hpc ht h
        rw [entryLo_eq reads hk, entryHi_eq reads hk] at h1 h3
        rw [entryLo_eq reads hk] at h2
        have hword := (entryOk_word reads ok n.toNat pc.toNat fun hc => by
          have tag := (reads.2 hk).2.2.2.2.2 hc
          have off : oneOf 0x4F8 (wordClass ver w.toUInt32.toUInt8).toUInt8 = true := by
            revert hc
            exact u8_all (P := fun c => (c == 6 || c == 7 || c == 10) = true → oneOf 0x4F8 c = true) (by decide +kernel) _
          unfold wordLo at h2
          dsimp only at h2
          rw [IrOpView.byte0_packLo, IrOpView.half2_packLo, off, ite_eq_left rfl] at h2
          exact h2 tag).2
        obtain ⟨i, c1, c2, c3, c4, c5⟩ := word_ok ver text n.toNat pc.toNat perm _ _ _ _ _ hr hk hword
        exact next ⟨_, i, hr, c1, c2, c3, c4, c5⟩ h3 h1
      · split at h
        · rename_i ok
          obtain ⟨ok, target⟩ := callFast_ok hn hpc ht ok
          obtain ⟨i, c1, c2, c3, c4, c5⟩ := call_ok ver text n.toNat pc.toNat perm hz (by rw [hwd]; exact ok)
          rw [hwd] at c3 c5
          rw [target] at c5
          obtain ⟨bits', h1, -, h3⟩ := markThen_some hn hpc ht h
          exact next ⟨_, i, hr, c1, c2, c3, c4, c5⟩ h3 h1
        · split at h
          · rename_i ok
            obtain ⟨i, c1, c2, c3, c4, c5⟩ := wide_ok ver text n.toNat pc.toNat perm hz (by rw [hwd]; exact ok)
            rw [hwd] at c3 c5
            split at h
            · rename_i hlt2
              have hpc2 := UInt32.lt_iff_toNat_lt.mp hlt2
              have hp2 : (pc + 1 + 1).toNat = pc.toNat + 1 + 1 := by
                rw [u32_add_toNat (by rw [hp1]; show pc.toNat + 1 + 1 < 2 ^ 32; omega), hp1]; rfl
              have e := put_eq hn hpc hsz (IrOpView.packLo 6 0 (wDst w) 0 0 0) ((wImm w).toUInt64 ||| ((wImm (wordAt text (pc.toNat + 1))).toUInt64 <<< 32))
              have := ih (n.toNat - (pc + 1 + 1).toNat) (by omega) (pc + 1 + 1) _ _ S B rfl (by rw [e, writeU64LE_size, writeU64LE_size, hsz])
                (fun q h1 h2 => by
                  rw [e, readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega)]
                  exact zero q (by omega) h2) h
              rw [hp2, e] at this
              refine right_two (by omega) hsz (zero _ (by omega) (by omega)) ⟨_, i, hr, c1, c2, c3, c4, c5⟩ (by rw [IrOpView.byte0_packLo]; decide) ?_ this
              unfold wideOk at ok
              simp only [Bool.and_eq_true, beq_iff_eq] at ok
              unfold opcAt
              rw [← UInt64.toUInt8_toUInt32]
              exact ok.2
            · cases h
          · split at h
            · cases h
            · rename_i lo hi hrare
              obtain ⟨bits', h1, -, h3⟩ := markThen_some hn hpc ht h
              exact next (rareSlot_step hrare) h3 h1
    · rename_i hge
      have hge : n.toNat ≤ pc.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hge)
      cases h
      refine ⟨by rw [verifyRawDecodeLoop, dite_eq_right (by omega)], fun q h1 h2 => by omega, fun nb _ => ?_⟩
      rw [show n.toNat - pc.toNat = 0 by omega]; rfl

#trjitt_verify_axioms walk_right

/-! ## The front end -/

/-- `verifyRawToPackedExact` by the walk. What the walk does not take goes there: it finds the error, or finds none. -/
def frontWalk (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat := 0) : Except VerifyError PackedIrProg :=
  let n := code.size / 8
  if code.size = 8 * n ∧ n < 2 ^ 27 ∧ entryPc < n then
    match walk ver (table ver) code ver.staticSyscalls n.toUInt32 0 (zeroByteArray (16 * n)) (((BitSet.empty n).set 0).set entryPc).bytes with
    | some (slots, bits) => .ok { version := ver, cfg, entryPc, numSlots := n, slots, leaders := ⟨n, bits⟩, rawText := code }
    | none => verifyRawToPackedExact ver cfg code entryPc
  else verifyRawToPackedExact ver cfg code entryPc

private theorem set_numBits (bs : BitSet) (i : Nat) : (bs.set i).numBits = bs.numBits := by
  unfold BitSet.set; dsimp only; split <;> rfl

theorem frontWalk_eq : @verifyRawToPackedExact = @frontWalk := by
  funext ver cfg code entryPc
  unfold frontWalk
  dsimp only
  split
  · rename_i hg
    obtain ⟨h1, h2, h3⟩ := hg
    generalize hn : code.size / 8 = n at *
    have en : n.toUInt32.toNat = n := toUInt32_toNat h2
    split
    · rename_i S B hwalk
      obtain ⟨d, f, m⟩ := walk_right (n := n.toUInt32) (by omega) (by omega) _ 0 _ _ S B rfl (by rw [zeroByteArray_size, en])
        (fun q _ _ => readU64LE_zeroByteArray _ _) hwalk
      rw [en] at d f m
      have m := m n (fun q hq => f q (Nat.zero_le _) hq)
      have hbs : (⟨n, (((BitSet.empty n).set 0).set entryPc).bytes⟩ : BitSet) = ((BitSet.empty n).set 0).set entryPc := by
        have : (((BitSet.empty n).set 0).set entryPc).numBits = n := by rw [set_numBits, set_numBits]; rfl
        cases hb : ((BitSet.empty n).set 0).set entryPc
        rw [hb] at this
        rw [← this]
      rw [hbs] at m
      have d : verifyRawDecodeLoop ver code n 0 (zeroByteArray (16 * n)) ver.staticSyscalls = .ok S := d
      have m : verifyRawMarkLeadersLoopExact n S ver.staticSyscalls n 0 (((BitSet.empty n).set 0).set entryPc) = .ok ⟨n, B⟩ := m
      have e0 : (code.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have e8 : (code.size % 8 != 0) = false := by rw [show code.size % 8 = 0 by omega]; rfl
      unfold verifyRawToPackedExact
      rw [ite_eq_left (by omega : code.size / 8 < 2 ^ 32), hn]
      simp only [e0, e8, Bool.false_eq_true, ↓reduceIte, show ¬ entryPc ≥ n by omega, d, m, bind, Except.bind, pure, Except.pure]
    · rfl
  · rfl

/-- What the exports compile to. `verifyAndLiftPacked` stands for `verifyRawToPackedExact` in modules that do not import this one. -/
@[csimp] theorem verifyAndLiftPacked_eq_walk : @verifyAndLiftPacked = @frontWalk :=
  verifyAndLiftPacked_eq_verifyRawToPackedExact.trans frontWalk_eq

#trjitt_verify_axioms frontWalk_eq
#trjitt_verify_axioms verifyAndLiftPacked_eq_walk

end Trjitt.Ir.FastFrontend
