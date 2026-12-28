import Trjitt.Backend.ColdOp
import Trjitt.Backend.SlotWord

/-!
# The indirect-call table in the walk that finds its entries

Every slot of the text has a cell: the index of its instruction in the dictionary, or a long entry with the label of the block that starts there. The
definition (`midTable`) makes an array of kinds first, reads it to make an array of indices, and reads both to write the cells. `midFast` goes over the slots
once and writes the cells at once; the long entries stay aside, a list for each group of 256 cells, until the labels are known.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64Emit

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend.ColdOp

abbrev fixupKindJmpRelax     : UInt8 := 2
abbrev fixupKindJccRelax     : UInt8 := 3
abbrev fixupKindPcTableEntry : UInt8 := 4

@[inline] def emitPcTableFixup (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  b.emitRel32Fixup targetId fixupKindPcTableEntry

/-- Word selected before choosing the short encoding or the long-entry tail. A label has 30 bits, so whether an entry is long
    is known before the labels are. -/
@[inline] abbrev pcCellWord (n : Nat) (doors : Array UInt32) (emptyOff : UInt32)
    (mids : Array UInt32) (pc entry : Nat) : UInt32 :=
  if entry == 0 then 0x40000000 ||| emptyOff
  else if entry < X64Stream.midBase then
    let id := entry - 1
    (if id < n then doors[id]! else pc.toUInt32) &&& 0x3fffffff
  else
    let p := entry - X64Stream.midBase
    0x40000000 ||| (if p < mids.size then mids[p]! else emptyOff)

/-- The stream records an interior slot as midBase + pc. Reuse the cursor
    directly for that lookup. A supplied table can also name a different slot. -/
@[inline] def pcCellWordFast (n : Nat) (doors : Array UInt32) (emptyOff : UInt32)
    (mids : Array UInt32) (pc entry : Nat) : UInt32 :=
  if entry == X64Stream.midBase + pc then
    0x40000000 ||| (if h : pc < mids.size then mids[pc] else emptyOff)
  else pcCellWord n doors emptyOff mids pc entry

@[local csimp] theorem pcCellWord_eq_fast : pcCellWord = pcCellWordFast := by
  funext n doors emptyOff mids pc entry
  unfold pcCellWordFast
  split
  · rename_i h
    rw [beq_iff_eq] at h
    subst entry
    have nz : (X64Stream.midBase + pc == 0) = false :=
      beq_eq_false_iff_ne.mpr (by unfold X64Stream.midBase; omega)
    have ge : ¬ X64Stream.midBase + pc < X64Stream.midBase := by omega
    by_cases hpc : pc < mids.size
    · simp [pcCellWord, nz, ge, hpc, getElem!_pos mids pc hpc]
    · simp [pcCellWord, nz, ge, hpc]
  · rfl

#trjitt_verify_axioms pcCellWord_eq_fast

/-- The cells of one indirect-call group, followed separately by the long entries. -/
abbrev pcCells (val : Nat → UInt32) (group : Nat) (start : CodeBuf) : CodeBuf × Array UInt32 := Id.run do
  let mut cb := start
  let mut tail : Array UInt32 := #[]
  for pc in [group*256 : group*256+256] do
    let value := val pc
    if value >= 0x40000000 && value < 0x4000ff00 then
      cb := cb.emitU16LE value.toUInt16
    else
      cb := cb.emitU16LE (0xff00 + tail.size.toUInt16)
      tail := tail.push value
  return (cb, tail)

/-- Keep both accumulators separate across short cells. Only the group's
    final result needs a pair, and neither fixups nor labels change here. -/
@[specialize] def putCellsNat (val : Nat → UInt32) :
    Nat → Nat → ByteArray → Array UInt32 → ByteArray × Array UInt32
  | 0, _, bytes, tail => (bytes, tail)
  | n+1, pc, bytes, tail =>
    let v := val pc
    let small := v >= 0x40000000 && v < 0x4000ff00
    let u := if small then v.toUInt16 else 0xff00 + tail.size.toUInt16
    putCellsNat val n (pc+1) (CodeBuf.pushPair bytes u.toUInt8 (u >>> 8).toUInt8)
      (if small then tail else tail.push v)

/-- Within a 256-cell group the absolute slot is also the loop counter.
    Keep it unboxed and use the general loop if the exclusive end does not fit. -/
@[specialize] def putCells (val : Nat → UInt32) (stop pc : UInt32)
    (bytes : ByteArray) (tail : Array UInt32) : ByteArray × Array UInt32 :=
  if h : pc < stop then
    let v := val pc.toNat
    let small := v >= 0x40000000 && v < 0x4000ff00
    let u := if small then v.toUInt16 else 0xff00 + tail.size.toUInt16
    putCells val stop (pc + 1) (CodeBuf.pushPair bytes u.toUInt8 (u >>> 8).toUInt8)
      (if small then tail else tail.push v)
  else (bytes, tail)
termination_by stop.toNat - pc.toNat
decreasing_by
  have hp := UInt32.lt_iff_toNat_lt.mp h
  have hs := stop.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
  omega

theorem putCells_eq (val : Nat → UInt32) (stop : UInt32) :
    ∀ (n : Nat) (pc : UInt32) (bytes : ByteArray) (tail : Array UInt32),
      pc.toNat + n = stop.toNat →
      putCells val stop pc bytes tail = putCellsNat val n pc.toNat bytes tail := by
  intro n
  induction n with
  | zero =>
    intro pc bytes tail eq
    rw [putCells, dite_eq_right (show ¬ pc < stop from fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega), putCellsNat]
  | succ n ih =>
    intro pc bytes tail eq
    have hs := stop.toNat_lt
    have next : (pc + 1).toNat = pc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
      omega
    have lt : pc < stop := UInt32.lt_iff_toNat_lt.mpr (by omega)
    rw [putCells, dite_eq_left lt, putCellsNat, ih (pc+1) _ _ (by omega), next]

@[inline] def putGroup (val : Nat → UInt32) (pc : Nat) (bytes : ByteArray) :
    ByteArray × Array UInt32 :=
  if pc + 256 < 2 ^ 32 then putCells val (pc + 256).toUInt32 pc.toUInt32 bytes #[]
  else putCellsNat val 256 pc bytes #[]

theorem putGroup_eq (val : Nat → UInt32) (pc : Nat) (bytes : ByteArray) :
    putGroup val pc bytes = putCellsNat val 256 pc bytes #[] := by
  unfold putGroup
  split
  · rename_i h
    have hp : pc.toUInt32.toNat = pc := Nat.mod_eq_of_lt (by show pc < 2^32; omega)
    have hs : (pc + 256).toUInt32.toNat = pc + 256 := Nat.mod_eq_of_lt h
    rw [putCells_eq val _ 256 _ _ _ (by omega), hp]
  · rfl

@[inline] def pcCellsFast (val : Nat → UInt32) (group : Nat) (start : CodeBuf) :
    CodeBuf × Array UInt32 :=
  match start with
  | ⟨bytes, pcs, fs⟩ =>
    let (out, tail) := putGroup val (group*256) bytes
    (⟨out, pcs, fs⟩, tail)

@[csimp] theorem pcCells_eq_fast : pcCells = pcCellsFast := by
  funext val group start
  rcases start with ⟨bytes, pcs, fs⟩
  let step := fun (pc : Nat) (r : CodeBuf × Array UInt32) =>
    let v := val pc
    if v >= 0x40000000 && v < 0x4000ff00 then
      (pure (.yield (r.1.emitU16LE v.toUInt16, r.2)) : Id (ForInStep (CodeBuf × Array UInt32)))
    else
      pure (.yield (r.1.emitU16LE (0xff00 + r.2.size.toUInt16), r.2.push v))
  have loop : ∀ n pc b tl,
      (forIn (List.range' pc n) (CodeBuf.mk b pcs fs, tl) step : Id _).run =
      let (out, tail) := putCellsNat val n pc b tl
      (CodeBuf.mk out pcs fs, tail) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro pc b tl
      rw [List.range'_succ, List.forIn_cons, putCellsNat]
      dsimp only [step]
      split <;> exact ih _ _ _
  unfold pcCells pcCellsFast
  simp only [Id.run_bind, Id.run_pure, putGroup_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  have h := loop 256 (group*256) bytes #[]
  simp [Std.Legacy.Range.size, step] at h ⊢
  rw [h]
  exact ⟨rfl, rfl⟩

#trjitt_verify_axioms pcCells_eq_fast

/-- The table for cells whose words are `val`, behind the code in `b`: a word for each group, then its cells and its long entries. -/
def pcTableOf (numSlots : Nat) (val : Nat → UInt32) (b : CodeBuf) : CodeBuf := Id.run do
  let groups := (numSlots + 255) / 256
  let base := b.bytes.size
  let mut cb := b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * groups))
  for group in [:groups] do
    let offset := (cb.bytes.size - base).toUInt32
    cb := cb.withBytes fun bytes =>
      Trjitt.FastByteSlab.baWriteU32LE bytes (base + 4 * group) offset
    let (out, tail) := pcCells val group cb
    cb := out
    for value in tail do
      cb := if value >= 0x40000000 then cb.emitU32LE value else emitPcTableFixup cb value
  return cb

/-- What the cold pool holds for the slots inside blocks, and the writer of the table for the labels `doors` of the blocks. -/
abbrev MidTable := ColdPool → ColdPool × (Array UInt32 → CodeBuf → CodeBuf)

/-- The table for the targets `callx` of `n` blocks. -/
def midTable (ir : PackedIrProg) (n : Nat) (callx : Array Nat) : MidTable := fun pool =>
  let (p, empty, mids) := pool.addMidEntriesBy ir callx.size (fun pc => callx[pc]! >= X64Stream.midBase)
  (p, fun doors => pcTableOf ir.numSlots fun pc => pcCellWord n doors empty mids pc (if pc < callx.size then callx[pc]! else 0))

/-! ## One walk -/

/-- The entry for a slot: 0, or the number of its block and one. -/
@[inline] def seedAt (seeds : Array Nat) (pc : Nat) : Nat := if h : pc < seeds.size then seeds[pc] else 0

/-- The word of a cell before the labels are known: the number of a block, or an index with bit 30. -/
@[inline] def wordOf (s : Nat) (i : UInt32) : UInt32 := if s == 0 then 0x40000000 ||| i else (s - 1).toUInt32

/-- The leader bit of slot `c`. -/
@[inline] def leads (b : ByteArray) (c : UInt64) : Bool :=
  let k := (c >>> 3).toNat
  if k < b.size then ((b.get! k >>> (c.toUInt8 &&& 7)) &&& 1) == 1 else false

@[inline] def isShort (v : UInt32) : Bool := v >= 0x40000000 && v < 0x4000ff00

/-- The cells from slot `pc` to `stop`, which are in one group. -/
def midRun (ir : PackedIrProg) (seeds : Array Nat) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) (stop pc : UInt32) (p : ColdPool) (cells : ByteArray)
    (tail : Array UInt32) (memo : ByteArray) : (ColdPool × ByteArray) × ByteArray × Array UInt32 :=
  if h : pc < stop then
    let s := seedAt seeds pc.toUInt64.toNat
    if s != 0 || (SlotWord.lo ir pc).toUInt8 == 0 || leads ir.leaders.bytes pc.toUInt64 then
      let v := wordOf s empty
      let small := isShort v
      let u := if small then v.toUInt16 else 0xff00 + tail.size.toUInt16
      midRun ir seeds empty isEmpty mask stop (pc + 1) p (CodeBuf.pushPair cells u.toUInt8 (u >>> 8).toUInt8) (if small then tail else tail.push v) memo
    else
      ColdPool.midStep ir empty isEmpty mask pc.toNat
        (Trjitt.FastByteSlab.baReadU64LE ir.rawText (8 * pc.toUInt64).toNat) p memo fun p i memo =>
          let v := 0x40000000 ||| i
          let small := isShort v
          let u := if small then v.toUInt16 else 0xff00 + tail.size.toUInt16
          midRun ir seeds empty isEmpty mask stop (pc + 1) p (CodeBuf.pushPair cells u.toUInt8 (u >>> 8).toUInt8) (if small then tail else tail.push v) memo
  else ((p, memo), (cells, tail))
termination_by stop.toNat - pc.toNat
decreasing_by all_goals
  have h := UInt32.lt_iff_toNat_lt.mp h
  have := stop.toNat_lt
  have : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  omega

/-- `k` groups from group `g` on. The last one is filled up with empty entries. -/
def midGroups (ir : PackedIrProg) (seeds : Array Nat) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) :
    Nat → Nat → ColdPool → ByteArray → Array (Array UInt32) → ByteArray → (ColdPool × ByteArray) × Array (Array UInt32)
  | 0, _, p, cells, tails, _ => ((p, cells), tails)
  | k + 1, g, p, cells, tails, memo =>
    let stop := min ((g + 1) * 256) ir.numSlots
    match midRun ir seeds empty isEmpty mask stop.toUInt32 (g * 256).toUInt32 p cells #[] memo with
    | ((p, memo), (cells, tail)) =>
      let (cells, tail) := putCellsNat (fun _ => 0x40000000 ||| empty) ((g + 1) * 256 - stop) stop cells tail
      midGroups ir seeds empty isEmpty mask k (g + 1) p cells (tails.push tail) memo

/-- The label behind the word of a long entry. -/
@[inline] def labelOf (doors : Array UInt32) (v : UInt32) : UInt32 := if v >= 0x40000000 then v else doors[v.toNat]! &&& 0x3fffffff

/-- `pcTableOf` from finished cells. -/
def pcTableFrom (numSlots : Nat) (cells : ByteArray) (tails : Array (Array UInt32)) (doors : Array UInt32) (b : CodeBuf) : CodeBuf := Id.run do
  let groups := (numSlots + 255) / 256
  let base := b.bytes.size
  let mut cb := b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * groups))
  for group in [:groups] do
    let offset := (cb.bytes.size - base).toUInt32
    cb := cb.withBytes fun bytes =>
      Trjitt.FastByteSlab.baWriteU32LE bytes (base + 4 * group) offset
    cb := cb.withBytes fun bytes => cells.copySlice (512 * group) bytes bytes.size 512 false
    for v in tails[group]! do
      let value := labelOf doors v
      cb := if value >= 0x40000000 then cb.emitU32LE value else emitPcTableFixup cb value
  return cb

/-- The table from the blocks' entries alone. -/
def midFast (ir : PackedIrProg) (seeds : Array Nat) : MidTable := fun pool =>
  let (p, empty) := pool.intern (packColdWord coldOpcEmpty 0 0 0 0) none
  let mask := (2 ^ Nat.log2 (ir.numSlots / 4 + 1)).toUInt64 - 1
  let groups := (ir.numSlots + 255) / 256
  let ((p, cells), tails) := midGroups ir seeds empty (fun q => q < ir.numSlots && ir.getSlot q == .empty) mask groups 0 p (ByteArray.emptyWithCapacity (512 * groups)) (Array.emptyWithCapacity groups)
    (zeroByteArray (12 * (mask.toNat + 1)))
  (p, pcTableFrom ir.numSlots cells tails)

/-! ## It is the same table -/

section
variable (ir : PackedIrProg) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64)

theorem midStep_next {α : Type} (pc : Nat) (raw : UInt64) (p : ColdPool) (memo : ByteArray) (next : ColdPool → UInt32 → ByteArray → α) :
    ColdPool.midStep ir empty isEmpty mask pc raw p memo next =
      (fun r : (ColdPool × UInt32) × ByteArray => next r.1.1 r.1.2 r.2) (ColdPool.midStep ir empty isEmpty mask pc raw p memo fun q i m => ((q, i), m)) := by
  unfold ColdPool.midStep
  dsimp only
  (repeat' split) <;> rfl

/-- What the walk of the definition does at one slot. -/
def one (pc : Nat) (p : ColdPool) (memo : ByteArray) : (ColdPool × UInt32) × ByteArray :=
  if mid pc then ColdPool.midStep ir empty isEmpty mask pc (ColdPool.textAt ir.rawText pc) p memo fun q i m => ((q, i), m) else ((p, empty), memo)

def iter : Nat → Nat → ColdPool → Array UInt32 → ByteArray → (ColdPool × Array UInt32) × ByteArray
  | 0, _, p, o, m => ((p, o), m)
  | k + 1, pc, p, o, m => iter k (pc + 1) (one ir mid empty isEmpty mask pc p m).1.1 (o.push (one ir mid empty isEmpty mask pc p m).1.2) (one ir mid empty isEmpty mask pc p m).2

theorem go_iter (count : Nat) : ∀ (k pc : Nat) (p : ColdPool) (o : Array UInt32) (m : ByteArray), pc + k ≤ count →
    ColdPool.addMidEntriesByFast.go ir count mid empty isEmpty mask pc k p o m = (iter ir mid empty isEmpty mask k pc p o m).1
  | 0, _, _, _, _, _ => rfl
  | k + 1, pc, p, o, m, h => by
    rw [ColdPool.addMidEntriesByFast.go, ite_eq_right (by omega), iter]
    unfold one
    split
    · rw [midStep_next]; exact go_iter count k _ _ _ _ (by omega)
    · exact go_iter count k _ _ _ _ (by omega)

theorem iter_add : ∀ (a b pc : Nat) (p : ColdPool) (o : Array UInt32) (m : ByteArray),
    iter ir mid empty isEmpty mask (a + b) pc p o m =
      iter ir mid empty isEmpty mask b (pc + a) (iter ir mid empty isEmpty mask a pc p o m).1.1 (iter ir mid empty isEmpty mask a pc p o m).1.2
        (iter ir mid empty isEmpty mask a pc p o m).2
  | 0, b, pc, p, o, m => by rw [Nat.zero_add]; rfl
  | a + 1, b, pc, p, o, m => by
    rw [show a + 1 + b = a + b + 1 by omega, iter, iter_add a b, iter, show pc + 1 + a = pc + (a + 1) by omega]

theorem iter_offs : ∀ (k pc : Nat) (p : ColdPool) (o : Array UInt32) (m : ByteArray),
    (iter ir mid empty isEmpty mask k pc p o m).1.2.size = o.size + k ∧
      ∀ j, j < o.size → (iter ir mid empty isEmpty mask k pc p o m).1.2[j]! = o[j]!
  | 0, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | k + 1, pc, p, o, m => by
    rw [iter]
    obtain ⟨h1, h2⟩ := iter_offs k (pc + 1) (one ir mid empty isEmpty mask pc p m).1.1 (o.push (one ir mid empty isEmpty mask pc p m).1.2) (one ir mid empty isEmpty mask pc p m).2
    rw [Array.size_push] at h1 h2
    refine ⟨by omega, fun j hj => ?_⟩
    rw [h2 j (by omega), getElem!_pos _ j (by rw [Array.size_push]; omega), Array.getElem_push_lt hj, getElem!_pos o j hj]
end

theorem push_last (o : Array UInt32) (i : UInt32) {n : Nat} (h : o.size = n) : (o.push i)[n]! = i := by
  subst h
  rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem leads_eq (bs : BitSet) (c : UInt64) : leads bs.bytes c = bs.test c.toNat := by
  have h1 : (c >>> 3).toNat = c.toNat / 8 := by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : c.toUInt8 &&& 7 = (c.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt64.toNat_toUInt8, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    show _ = c.toNat % 8 % 256
    omega
  unfold leads BitSet.test
  simp only [h1, h2]

/-- A slot inside a block that holds an instruction. -/
def inside (ir : PackedIrProg) (seeds : Array Nat) (pc : Nat) : Bool := seedAt seeds pc == 0 && !(ir.getSlot pc == .empty) && !ir.isLeader pc

theorem tag_empty (ir : PackedIrProg) (pc : UInt32) (h : 16 * pc.toNat + 16 ≤ ir.slots.size) : ((SlotWord.lo ir pc).toUInt8 == 0) = (ir.getSlot pc.toNat == .empty) := by
  have := Reach.emptySlotFast_eq ir pc.toNat
  unfold Reach.emptySlotFast at this
  rw [ite_eq_left h] at this
  rw [SlotWord.lo_eq]; exact this

section
variable (ir : PackedIrProg) (seeds : Array Nat) (mid : Nat → Bool) (empty : UInt32) (mask : UInt64) (W : Nat → UInt32) (isE : Nat → Bool)

theorem midRun_eq (hs : 16 * ir.numSlots ≤ ir.slots.size) (hm : ∀ q, q < ir.numSlots → mid q = inside ir seeds q) (stop : UInt32) (hstop : stop.toNat ≤ ir.numSlots) :
    ∀ (k : Nat) (pc : UInt32) (p : ColdPool) (cells : ByteArray) (tail : Array UInt32) (memo : ByteArray) (o : Array UInt32),
      pc.toNat + k = stop.toNat → o.size = pc.toNat →
      (∀ j, pc.toNat ≤ j → j < stop.toNat → W j = wordOf (seedAt seeds j) (iter ir mid empty isE mask k pc.toNat p o memo).1.2[j]!) →
      midRun ir seeds empty isE mask stop pc p cells tail memo =
        (((iter ir mid empty isE mask k pc.toNat p o memo).1.1, (iter ir mid empty isE mask k pc.toNat p o memo).2), putCellsNat W k pc.toNat cells tail)
  | 0, pc, p, cells, tail, memo, o, hk, _, _ => by
    rw [midRun, dite_eq_right (show ¬ pc < stop from fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | k + 1, pc, p, cells, tail, memo, o, hk, ho, hW => by
    have lt : pc < stop := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have := stop.toNat_lt
    have next : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
    have e64 : pc.toUInt64.toNat = pc.toNat := UInt32.toNat_toUInt64 pc
    have raw : ColdPool.textAt ir.rawText pc.toNat = Trjitt.FastByteSlab.baReadU64LE ir.rawText (8 * pc.toUInt64).toNat := by
      unfold ColdPool.textAt
      have wide : pc.toNat.toUInt64 = pc.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [e64]; exact Nat.mod_eq_of_lt (by show pc.toNat < 2 ^ 64; have := pc.toNat_lt; omega)
      rw [ite_eq_left (show pc.toNat < 0x100000000 from pc.toNat_lt), wide]
    have ih := fun (q : ColdPool) (i : UInt32) (m' : ByteArray) (cells' : ByteArray) (tail' : Array UInt32)
        (e : one ir mid empty isE mask pc.toNat p memo = ((q, i), m')) (hv : ∀ j, pc.toNat + 1 ≤ j → j < stop.toNat →
          W j = wordOf (seedAt seeds j) (iter ir mid empty isE mask k (pc.toNat + 1) q (o.push i) m').1.2[j]!) =>
      midRun_eq hs hm stop hstop k (pc + 1) q cells' tail' m' (o.push i) (by omega) (by rw [Array.size_push, ho, next]) (by rw [next]; exact hv)
    simp only [next] at ih
    rw [iter] at hW ⊢
    generalize e1 : one ir mid empty isE mask pc.toNat p memo = r at hW ⊢
    obtain ⟨⟨q, i⟩, m'⟩ := r
    dsimp only at hW ⊢
    have hw : W pc.toNat = wordOf (seedAt seeds pc.toNat) i := by
      rw [hW pc.toNat (Nat.le_refl _) (by omega), (iter_offs ir mid empty isE mask k (pc.toNat + 1) q (o.push i) m').2 pc.toNat (by rw [Array.size_push]; omega),
        push_last o i ho]
    have ih := fun cells' tail' => ih q i m' cells' tail' e1 fun j h1 h2 => hW j (by omega) h2
    have m0 := hm pc.toNat (by omega)
    rw [midRun, dite_eq_left lt, putCellsNat, hw]
    dsimp only
    rw [e64, leads_eq, e64, tag_empty ir pc (by omega), ← raw]
    unfold one at e1
    split
    · rename_i c
      have mf : mid pc.toNat = false := by
        rw [m0]; unfold inside
        show (_ && _ && !ir.leaders.test pc.toNat) = false
        revert c
        generalize seedAt seeds pc.toNat = s
        cases (ir.getSlot pc.toNat == IrOpView.empty) <;> cases ir.leaders.test pc.toNat <;> simp
      rw [mf] at e1
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1
      exact ih _ _
    · rename_i c
      have c' : seedAt seeds pc.toNat = 0 ∧ (ir.getSlot pc.toNat == IrOpView.empty) = false ∧ ir.leaders.test pc.toNat = false := by
        simpa [and_assoc] using c
      have mt : mid pc.toNat = true := by
        rw [m0]; unfold inside
        show (_ && _ && !ir.leaders.test pc.toNat) = true
        rw [c'.1, c'.2.1, c'.2.2]; rfl
      rw [ite_eq_left mt] at e1
      rw [midStep_next, e1, c'.1]
      exact ih _ _

theorem putCellsNat_add (f : Nat → UInt32) : ∀ (a b pc : Nat) (cells : ByteArray) (tail : Array UInt32),
    putCellsNat f (a + b) pc cells tail = putCellsNat f b (pc + a) (putCellsNat f a pc cells tail).1 (putCellsNat f a pc cells tail).2
  | 0, b, pc, cells, tail => by rw [Nat.zero_add]; rfl
  | a + 1, b, pc, cells, tail => by
    rw [show a + 1 + b = a + b + 1 by omega, putCellsNat, putCellsNat_add f a b, putCellsNat, show pc + 1 + a = pc + (a + 1) by omega]

theorem putCellsNat_congr {f g : Nat → UInt32} : ∀ (k pc : Nat) (cells : ByteArray) (tail : Array UInt32), (∀ j, pc ≤ j → j < pc + k → f j = g j) →
    putCellsNat f k pc cells tail = putCellsNat g k pc cells tail
  | 0, _, _, _, _ => rfl
  | k + 1, pc, cells, tail, h => by
    rw [putCellsNat, putCellsNat, h pc (Nat.le_refl _) (by omega)]
    exact putCellsNat_congr k _ _ _ fun j h1 h2 => h j (by omega) (by omega)

/-- The cells of `k` groups from `g` on. -/
def pack : Nat → Nat → ByteArray → Array (Array UInt32) → ByteArray × Array (Array UInt32)
  | 0, _, cells, tails => (cells, tails)
  | k + 1, g, cells, tails => pack k (g + 1) (putCellsNat W 256 (g * 256) cells #[]).1 (tails.push (putCellsNat W 256 (g * 256) cells #[]).2)

theorem midGroups_eq (hs : 16 * ir.numSlots ≤ ir.slots.size) (hn : ir.numSlots < 2 ^ 31) (hm : ∀ q, q < ir.numSlots → mid q = inside ir seeds q)
    (hW : ∀ j, ir.numSlots ≤ j → W j = 0x40000000 ||| empty) :
    ∀ (k g : Nat) (p : ColdPool) (cells : ByteArray) (tails : Array (Array UInt32)) (memo : ByteArray) (o : Array UInt32),
      g + k = (ir.numSlots + 255) / 256 → (0 < k → o.size = g * 256) →
      (∀ j, g * 256 ≤ j → j < ir.numSlots → W j = wordOf (seedAt seeds j) (iter ir mid empty isE mask (ir.numSlots - g * 256) (g * 256) p o memo).1.2[j]!) →
      midGroups ir seeds empty isE mask k g p cells tails memo =
        (((iter ir mid empty isE mask (ir.numSlots - g * 256) (g * 256) p o memo).1.1, (pack W k g cells tails).1), (pack W k g cells tails).2)
  | 0, g, p, cells, tails, memo, o, hk, _, _ => by
    rw [show ir.numSlots - g * 256 = 0 by omega]; rfl
  | k + 1, g, p, cells, tails, memo, o, hk, ho, hw => by
    have ho := ho (by omega)
    generalize hst : min ((g + 1) * 256) ir.numSlots = stop
    have s1 : stop.toUInt32.toNat = stop := Nat.mod_eq_of_lt (by omega)
    have s2 : (g * 256).toUInt32.toNat = g * 256 := Nat.mod_eq_of_lt (by omega)
    have split : ir.numSlots - g * 256 = (stop - g * 256) + (ir.numSlots - stop) := by omega
    rw [split, iter_add, show g * 256 + (stop - g * 256) = stop by omega] at hw ⊢
    have O1 := iter_offs ir mid empty isE mask (stop - g * 256) (g * 256) p o memo
    generalize hr : iter ir mid empty isE mask (stop - g * 256) (g * 256) p o memo = r at hw O1 ⊢
    have run := midRun_eq ir seeds mid empty mask W isE hs hm stop.toUInt32 (by omega) (stop - g * 256) (g * 256).toUInt32 p cells #[] memo o (by omega) (by rw [s2]; exact ho)
      (fun j h1 h2 => by
        rw [s2] at h1 ⊢
        rw [s1] at h2
        rw [hr, hw j h1 (by omega), (iter_offs ir mid empty isE mask _ stop r.1.1 r.1.2 r.2).2 j (by omega)])
    rw [s2, hr] at run
    rw [midGroups]
    dsimp only
    rw [hst, run]
    dsimp only
    have pad := putCellsNat_congr (f := fun _ => 0x40000000 ||| empty) (g := W) ((g + 1) * 256 - stop) stop
      (putCellsNat W (stop - g * 256) (g * 256) cells #[]).1 (putCellsNat W (stop - g * 256) (g * 256) cells #[]).2
      (fun j h1 h2 => (hW j (by omega)).symm)
    have join := putCellsNat_add W (stop - g * 256) ((g + 1) * 256 - stop) (g * 256) cells #[]
    rw [show stop - g * 256 + ((g + 1) * 256 - stop) = 256 by omega, show g * 256 + (stop - g * 256) = stop by omega] at join
    rw [pad, ← join, pack]
    clear pad join run
    generalize (putCellsNat W 256 (g * 256) cells #[]).1 = cells'
    generalize tails.push (putCellsNat W 256 (g * 256) cells #[]).2 = tails'
    by_cases hlast : stop = ir.numSlots
    · have k0 : k = 0 := by omega
      subst k0
      rw [show ir.numSlots - stop = 0 by omega]; rfl
    · have full : stop = (g + 1) * 256 := by omega
      have go1 : g + 1 + k = (ir.numSlots + 255) / 256 := by omega
      have go2 : r.1.2.size = (g + 1) * 256 := by have := O1.1; omega
      subst full
      exact midGroups_eq hs hn hm hW k (g + 1) r.1.1 _ _ r.2 r.1.2 go1 (fun _ => go2) (fun j h1 h2 => hw j (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ g)) h1) h2)

theorem putCellsNat_front (f : Nat → UInt32) : ∀ (k pc : Nat) (cells : ByteArray) (tail : Array UInt32),
    (putCellsNat f k pc cells tail).1 = cells ++ (putCellsNat f k pc ByteArray.empty tail).1 ∧
      (putCellsNat f k pc cells tail).2 = (putCellsNat f k pc ByteArray.empty tail).2 ∧ (putCellsNat f k pc ByteArray.empty tail).1.size = 2 * k
  | 0, _, _, _ => ⟨ByteArray.append_empty.symm, rfl, rfl⟩
  | k + 1, pc, cells, tail => by
    have pair : ∀ (b : ByteArray) (x y : UInt8), CodeBuf.pushPair b x y = b ++ CodeBuf.pushPair ByteArray.empty x y := fun b x y => by
      apply ByteArray.ext
      simp [CodeBuf.pushPair]
      rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]; rfl
    rw [putCellsNat, putCellsNat]
    dsimp only
    generalize (if (f pc >= 0x40000000 && f pc < 0x4000ff00) = true then (f pc).toUInt16 else 0xff00 + tail.size.toUInt16) = u
    generalize (if (f pc >= 0x40000000 && f pc < 0x4000ff00) = true then tail else tail.push (f pc)) = tail'
    obtain ⟨h1, h2, h3⟩ := putCellsNat_front f k (pc + 1) (CodeBuf.pushPair cells u.toUInt8 (u >>> 8).toUInt8) tail'
    obtain ⟨h4, h5, _⟩ := putCellsNat_front f k (pc + 1) (CodeBuf.pushPair ByteArray.empty u.toUInt8 (u >>> 8).toUInt8) tail'
    refine ⟨?_, h2.trans h5.symm, ?_⟩
    · rw [h1, h4, pair cells, ByteArray.append_assoc]
    · rw [h4, ByteArray.size_append, h3]; show 2 + 2 * k = _; omega

/-- What `pack` leaves for each group. -/
theorem pack_spec : ∀ (k g : Nat) (cells : ByteArray) (tails : Array (Array UInt32)), cells.size = 512 * g → tails.size = g →
    (∀ j, j < g → tails[j]! = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).2 ∧
      cells.extract (512 * j) (512 * j + 512) = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).1) →
    ∀ j, j < g + k → (pack W k g cells tails).2[j]! = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).2 ∧
      (pack W k g cells tails).1.extract (512 * j) (512 * j + 512) = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).1
  | 0, _, _, _, _, _, h, j, hj => h j hj
  | k + 1, g, cells, tails, h1, h2, h, j, hj => by
    obtain ⟨f1, f2, f3⟩ := putCellsNat_front W 256 (g * 256) cells #[]
    rw [pack]
    refine pack_spec k (g + 1) _ _ (by rw [f1, ByteArray.size_append, f3]; omega) (by rw [Array.size_push, h2]) (fun i hi => ?_) j (by omega)
    by_cases e : i = g
    · subst i
      refine ⟨?_, ?_⟩
      · rw [getElem!_pos _ g (by rw [Array.size_push]; omega), ← f2]
        simp [← h2]
      · rw [f1]; exact ByteArray.extract_append_eq_right (by omega) (by omega)
    · obtain ⟨a, b⟩ := h i (by omega)
      refine ⟨?_, ?_⟩
      · rw [← a, getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt (by omega), getElem!_pos _ i (by omega)]
      · rw [f1, ← b, ByteArray.extract_append]
        rw [show 512 * i - cells.size = 0 by omega, show 512 * i + 512 - cells.size = 0 by omega]
        rw [show (putCellsNat W 256 (g * 256) ByteArray.empty #[]).1.extract 0 0 = ByteArray.empty from ByteArray.extract_eq_empty_iff.mpr (by omega), ByteArray.append_empty]
end

/-- Cells whose words are long at the same slots differ in their long entries alone. -/
theorem putCellsNat_map {f w : Nat → UInt32} {d : UInt32 → UInt32} (h1 : ∀ j, f j = d (w j)) (h2 : ∀ v, isShort v = true → d v = v)
    (h3 : ∀ v, isShort v = false → isShort (d v) = false) : ∀ (k pc : Nat) (cells : ByteArray) (tail : Array UInt32),
    putCellsNat f k pc cells (tail.map d) = ((putCellsNat w k pc cells tail).1, (putCellsNat w k pc cells tail).2.map d)
  | 0, _, _, _ => rfl
  | k + 1, pc, cells, tail => by
    rw [putCellsNat, putCellsNat, h1 pc]
    dsimp only
    have ih := putCellsNat_map h1 h2 h3 k (pc + 1)
    cases c : isShort (w pc) with
    | true =>
      have c' : (w pc >= 0x40000000 && w pc < 0x4000ff00) = true := c
      rw [h2 _ c]
      simp only [c', ↓reduceIte]
      exact ih _ _
    | false =>
      have c' : (w pc >= 0x40000000 && w pc < 0x4000ff00) = false := c
      have c2 : (d (w pc) >= 0x40000000 && d (w pc) < 0x4000ff00) = false := h3 _ c
      simp only [c', c2, Bool.false_eq_true, ↓reduceIte, Array.size_map, ← Array.map_push]
      exact ih _ _

theorem mask_small (x : UInt32) : isShort (x &&& 0x3fffffff) = false := by
  have h : ¬ x &&& 0x3fffffff ≥ 0x40000000 := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_and, show (0x3fffffff : UInt32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    show ¬ 2 ^ 30 ≤ _
    omega
  unfold isShort
  rw [decide_eq_false h, Bool.false_and]

/-- One group of the table, for its cells and its long entries. -/
def groupStep (base g : Nat) (cb : CodeBuf) (cells : CodeBuf → CodeBuf × Array UInt32) : CodeBuf :=
  let r := cells (cb.withBytes fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes (base + 4 * g) (cb.bytes.size - base).toUInt32)
  r.2.foldl (fun cb value => if value >= 0x40000000 then cb.emitU32LE value else emitPcTableFixup cb value) r.1

def ofStep (val : Nat → UInt32) (base g : Nat) (cb : CodeBuf) : CodeBuf := groupStep base g cb (pcCells val g)

def fromStep (doors : Array UInt32) (cells : ByteArray) (tails : Array (Array UInt32)) (base g : Nat) (cb : CodeBuf) : CodeBuf :=
  groupStep base g cb fun cb => (cb.withBytes fun bytes => cells.copySlice (512 * g) bytes bytes.size 512 false, tails[g]!.map (labelOf doors))

theorem step_eq (doors : Array UInt32) (cells : ByteArray) (tails : Array (Array UInt32)) (val : Nat → UInt32) (base g : Nat) (cb : CodeBuf)
    (h : ∀ c, pcCells val g c = (c.withBytes fun bytes => cells.copySlice (512 * g) bytes bytes.size 512 false, tails[g]!.map (labelOf doors))) :
    fromStep doors cells tails base g cb = ofStep val base g cb := by
  unfold fromStep ofStep groupStep
  rw [h]

theorem forIn_fold {α β : Type} (f : β → α → β) (l : List α) (b : β) : (forIn (m := Id) l b fun a b => pure (ForInStep.yield (f b a))) = pure (l.foldl f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons]; exact ih _

theorem pcTableOf_fold (numSlots : Nat) (val : Nat → UInt32) (b : CodeBuf) :
    pcTableOf numSlots val b = (List.range' 0 ((numSlots + 255) / 256)).foldl (fun cb g => ofStep val b.bytes.size g cb)
      (b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * ((numSlots + 255) / 256)))) := by
  unfold pcTableOf
  have e : (Std.Legacy.Range.mk 0 ((numSlots + 255) / 256) 1 Nat.one_pos).size = (numSlots + 255) / 256 := by simp [Std.Legacy.Range.size]
  refine (congrArg Id.run (bind_pure (m := Id) (forIn _ _ _))).trans ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range', e]
  refine Eq.trans ?_ (congrArg Id.run (forIn_fold (fun cb g => ofStep val b.bytes.size g cb) _ _))
  refine congrArg Id.run ?_
  congr 1
  funext g cb
  show _ = pure (ForInStep.yield (groupStep b.bytes.size g cb (pcCells val g)))
  unfold groupStep
  dsimp only
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact congrArg (fun x : Id CodeBuf => (x >>= fun cb => pure (ForInStep.yield cb) : Id _)) (forIn_fold _ _ _)

theorem pcTableFrom_fold (numSlots : Nat) (cells : ByteArray) (tails : Array (Array UInt32)) (doors : Array UInt32) (b : CodeBuf) :
    pcTableFrom numSlots cells tails doors b = (List.range' 0 ((numSlots + 255) / 256)).foldl (fun cb g => fromStep doors cells tails b.bytes.size g cb)
      (b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * ((numSlots + 255) / 256)))) := by
  unfold pcTableFrom
  have e : (Std.Legacy.Range.mk 0 ((numSlots + 255) / 256) 1 Nat.one_pos).size = (numSlots + 255) / 256 := by simp [Std.Legacy.Range.size]
  refine (congrArg Id.run (bind_pure (m := Id) (forIn _ _ _))).trans ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range', e]
  refine Eq.trans ?_ (congrArg Id.run (forIn_fold (fun cb g => fromStep doors cells tails b.bytes.size g cb) _ _))
  refine congrArg Id.run ?_
  congr 1
  funext g cb
  show _ = pure (ForInStep.yield (groupStep b.bytes.size g cb _))
  unfold groupStep
  dsimp only
  rw [← Array.forIn_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  exact congrArg (fun x : Id CodeBuf => (x >>= fun cb => pure (ForInStep.yield cb) : Id _)) (forIn_fold _ _ _)

/-- **Finished cells make the same table.** -/
theorem pcTableFrom_eq (numSlots : Nat) (val W : Nat → UInt32) (doors : Array UInt32) (cells : ByteArray) (tails : Array (Array UInt32)) (hv : ∀ j, val j = labelOf doors (W j))
    (h : ∀ j, j < (numSlots + 255) / 256 → tails[j]! = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).2 ∧
      cells.extract (512 * j) (512 * j + 512) = (putCellsNat W 256 (j * 256) ByteArray.empty #[]).1) (b : CodeBuf) :
    pcTableFrom numSlots cells tails doors b = pcTableOf numSlots val b := by
  have group : ∀ g cb, g < (numSlots + 255) / 256 → pcCells val g cb =
      (cb.withBytes fun bytes => cells.copySlice (512 * g) bytes bytes.size 512 false, tails[g]!.map (labelOf doors)) := fun g cb hg => by
    obtain ⟨t, c⟩ := h g hg
    rw [pcCells_eq_fast]
    unfold pcCellsFast
    rcases cb with ⟨bytes, pcs, fs⟩
    dsimp only [CodeBuf.withBytes]
    rw [putGroup_eq]
    have m := putCellsNat_map (f := val) (w := W) (d := labelOf doors) hv
      (fun v s => by
        unfold isShort at s; unfold labelOf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at s
        rw [ite_eq_left s.1])
      (fun v s => by
        unfold labelOf
        split
        · exact s
        · exact mask_small _) 256 (g * 256) bytes #[]
    rw [Array.map_empty] at m
    obtain ⟨f1, f2, f3⟩ := putCellsNat_front W 256 (g * 256) bytes #[]
    have ce : (cells.extract (512 * g) (512 * g + 512)).size = 512 := by rw [c, f3]
    rw [m, t, f1, f2, ← c, ByteArray.copySlice_eq_append]
    rw [ByteArray.size_extract] at ce
    clear m f1 f2 f3 c t
    rw [ByteArray.extract_zero_size]
    congr 2
    simp only [ByteArray.size_data]
    rw [show bytes.extract (bytes.size + min 512 (cells.size - 512 * g)) bytes.size = ByteArray.empty from ByteArray.extract_eq_empty_iff.mpr (by omega)]
    rw [ByteArray.append_empty]
  have loop : ∀ (l : List Nat) (cb : CodeBuf), (∀ g, g ∈ l → g < (numSlots + 255) / 256) →
      l.foldl (fun cb g => fromStep doors cells tails b.bytes.size g cb) cb = l.foldl (fun cb g => ofStep val b.bytes.size g cb) cb := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons g l ih =>
      intro cb h
      rw [List.foldl_cons, List.foldl_cons, step_eq doors cells tails val b.bytes.size g cb fun c => group g c (h g List.mem_cons_self)]
      exact ih _ fun g hg => h g (List.mem_cons_of_mem _ hg)
  rw [pcTableFrom_fold, pcTableOf_fold]
  exact loop _ _ fun g hg => by have := List.mem_range'_1.mp hg; omega

#trjitt_verify_axioms pcTableFrom_eq

/-! ### The entries the planner makes -/

open X64Stream (Header seed fill table midBase)

theorem set_get (t : Array Nat) (i j v : Nat) : (t.set! i v)[j]! = if i = j ∧ j < t.size then v else t[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < t.size
  · rw [getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj), Array.getElem_setIfInBounds hj, getElem!_pos t j hj]
    by_cases e : i = j <;> simp [e, hj]
  · rw [getElem!_neg _ j (by rw [Array.size_setIfInBounds]; exact hj), getElem!_neg t j hj, ite_eq_right (fun h => hj h.2)]

theorem fill_step (ir : PackedIrProg) (pc : Nat) (t : Array Nat) : fill ir (pc + 1) t =
    if ir.isLeader pc then fill ir pc t else if !(ir.getSlot pc == .empty) then fill ir pc (t.set! pc (midBase + pc.toUInt32.toNat)) else fill ir pc t := rfl

theorem fill_size (ir : PackedIrProg) : ∀ (k : Nat) (t : Array Nat), (fill ir k t).size = t.size
  | 0, _ => rfl
  | k + 1, t => by
    rw [fill_step]
    (repeat' split) <;> rw [fill_size ir k]
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem fill_get (ir : PackedIrProg) (j : Nat) : ∀ (k : Nat) (t : Array Nat), t.size < 2 ^ 32 → j < t.size →
    (fill ir k t)[j]! = if j < k ∧ ir.isLeader j = false ∧ (ir.getSlot j == .empty) = false then midBase + j else t[j]!
  | 0, t, _, _ => by rw [ite_eq_right (fun h => absurd h.1 (Nat.not_lt_zero _))]; rfl
  | k + 1, t, h, hj => by
    have next : ∀ t' : Array Nat, t'.size = t.size → (j ≠ k → t'[j]! = t[j]!) → (j = k → t'[j]! = if ir.isLeader j = false ∧ (ir.getSlot j == .empty) = false then midBase + j else t[j]!) →
        (fill ir k t')[j]! = if j < k + 1 ∧ ir.isLeader j = false ∧ (ir.getSlot j == .empty) = false then midBase + j else t[j]! := fun t' e a b => by
      rw [fill_get ir j k t' (by omega) (by omega)]
      by_cases hk : j = k
      · rw [ite_eq_right (fun g => absurd g.1 (by omega)), b hk]
        simp only [show j < k + 1 by omega, true_and]
      · rw [a hk]
        simp only [show (j < k + 1) = (j < k) from propext ⟨fun _ => by omega, fun _ => by omega⟩]
    rw [fill_step]
    split
    · rename_i l
      exact next t rfl (fun _ => rfl) fun e => by subst e; rw [ite_eq_right (fun g => by rw [l] at g; exact absurd g.1 (by decide))]
    · rename_i l
      split
      · rename_i e
        refine next _ (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]) (fun ne => ?_) (fun eq => ?_)
        · rw [set_get, ite_eq_right (fun g => ne g.1.symm)]
        · subst eq
          rw [set_get, ite_eq_left ⟨rfl, hj⟩, ite_eq_left ⟨by simpa using l, by simpa using e⟩]
          rw [show j.toUInt32.toNat = j from Nat.mod_eq_of_lt (by omega)]
      · rename_i e
        exact next t rfl (fun _ => rfl) fun eq => by subst eq; rw [ite_eq_right (fun g => e (by rw [g.2]; rfl))]

theorem seed_step (ir : PackedIrProg) (hs : Array Header) (n i : Nat) (t : Array Nat) : seed ir hs (n + 1) i t =
    seed ir hs n (i + 1) (if hs[i]!.startPc.toNat < ir.numSlots && ir.isLeader hs[i]!.startPc.toNat && !(ir.getSlot hs[i]!.startPc.toNat == .empty) then
      t.set! hs[i]!.startPc.toNat (if i.toUInt32 == 0xffffffff then 0 else i.toUInt32.toNat + 1) else t) := rfl

/-- An entry is nothing, or a block that starts at a leader. -/
def Seeded (ir : PackedIrProg) (n : Nat) (t : Array Nat) : Prop :=
  t.size = ir.numSlots ∧ ∀ j, t[j]! ≠ 0 → t[j]! ≤ n ∧ ir.isLeader j = true

theorem seed_seeded (ir : PackedIrProg) (hs : Array Header) : ∀ (n i : Nat) (t : Array Nat), i + n ≤ hs.size → Seeded ir hs.size t → Seeded ir hs.size (seed ir hs n i t)
  | 0, _, _, _, h => h
  | n + 1, i, t, hi, h => by
    rw [seed_step]
    apply seed_seeded ir hs n (i + 1) _ (by omega)
    split
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.1, fun j => ?_⟩
      rw [set_get]
      split
      · rename_i e
        intro _
        rw [← e.1]
        refine ⟨?_, c.1.2⟩
        have : i.toUInt32.toNat ≤ i := Nat.mod_le _ _
        split <;> omega
      · exact h.2 j
    · exact h

theorem iter_none (ir : PackedIrProg) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) (j : Nat) (hj : mid j = false) :
    ∀ (k pc : Nat) (p : ColdPool) (o : Array UInt32) (m : ByteArray), o.size = pc → pc ≤ j → j < pc + k →
      (iter ir mid empty isEmpty mask k pc p o m).1.2[j]! = empty
  | 0, _, _, _, _, _, _, _ => by omega
  | k + 1, pc, p, o, m, ho, h1, h2 => by
    rw [iter]
    by_cases e : j = pc
    · subst e
      rw [(iter_offs ir mid empty isEmpty mask k _ _ _ _).2 j (by rw [Array.size_push]; omega), push_last o _ ho]
      unfold one
      rw [hj]; rfl
    · exact iter_none ir mid empty isEmpty mask j hj k (pc + 1) _ _ _ (by rw [Array.size_push, ho]) (by omega) (by omega)

theorem index_word (x : UInt32) : 0x40000000 ||| x ≥ 0x40000000 := by
  rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_or]; exact Nat.left_le_or

/-- The entries of the blocks. -/
@[inline] def seedsOf (ir : PackedIrProg) (hs : Array Header) : Array Nat := seed ir hs hs.size 0 (Array.replicate ir.numSlots 0)

theorem seedsOf_seeded (ir : PackedIrProg) (hs : Array Header) : Seeded ir hs.size (seedsOf ir hs) := by
  refine seed_seeded ir hs hs.size 0 _ (by omega) ⟨Array.size_replicate, fun j h => absurd ?_ h⟩
  by_cases hj : j < ir.numSlots
  · rw [getElem!_pos _ j (by rw [Array.size_replicate]; exact hj), Array.getElem_replicate]
  · rw [getElem!_neg _ j (by rw [Array.size_replicate]; exact hj)]; rfl

theorem table_fill (ir : PackedIrProg) (hs : Array Header) : table ir hs = fill ir ir.numSlots (seedsOf ir hs) := by
  unfold table
  dsimp only
  split
  · rename_i h
    have h := beq_iff_eq.mp h
    have := (seedsOf_seeded ir hs).1
    rw [h]; exact (Array.eq_empty_of_size_eq_zero (this.trans h)).symm
  · rfl

/-- **One walk makes the table.** -/
theorem midFast_eq (ir : PackedIrProg) (hs : Array Header) (hn : ir.numSlots < 2 ^ 31) (hz : 16 * ir.numSlots ≤ ir.slots.size) (hh : hs.size < 2 ^ 30) :
    midFast ir (seedsOf ir hs) = midTable ir hs.size (table ir hs) := by
  funext pool
  obtain ⟨z1, z2⟩ := seedsOf_seeded ir hs
  rw [table_fill]
  have fs := fill_size ir ir.numSlots (seedsOf ir hs)
  have fg := fun j (hj : j < ir.numSlots) => fill_get ir j ir.numSlots (seedsOf ir hs) (by omega) (by omega)
  generalize seedsOf ir hs = seeds at z1 z2 fs fg
  generalize fill ir ir.numSlots seeds = callx at fs fg
  rw [z1] at fs
  have at_ : ∀ j, j < ir.numSlots → seedAt seeds j = seeds[j]! := fun j hj => by
    unfold seedAt; rw [dite_eq_left (by omega), getElem!_pos seeds j (by omega)]
  have hm : ∀ q, q < ir.numSlots → (decide (callx[q]! ≥ midBase)) = inside ir seeds q := fun q hq => by
    unfold inside
    rw [fg q hq, at_ q hq]
    have b := z2 q
    by_cases l : ir.isLeader q = true
    · rw [ite_eq_right (fun g => by rw [l] at g; exact absurd g.2.1 (by decide)), l]
      have : ¬ seeds[q]! ≥ midBase := by
        unfold midBase
        by_cases e : seeds[q]! = 0
        · omega
        · have := (b e).1; omega
      simp [this]
    · have e0 : seeds[q]! = 0 := by
        by_cases e : seeds[q]! = 0
        · exact e
        · exact absurd (b e).2 l
      have l := Bool.eq_false_iff.mpr l
      cases c : ir.getSlot q == IrOpView.empty with
      | true => rw [ite_eq_right (fun g => by simp at g), e0, l]; rfl
      | false => rw [ite_eq_left ⟨hq, l, rfl⟩, e0, l]; simp
  unfold midFast midTable ColdPool.addMidEntriesBy
  dsimp only
  generalize pool.intern (packColdWord coldOpcEmpty 0 0 0 0) none = r
  obtain ⟨p, empty⟩ := r
  dsimp only
  rw [ColdPool.addMid_go_eq, fs]
  generalize (2 ^ Nat.log2 (ir.numSlots / 4 + 1)).toUInt64 - 1 = mask
  generalize zeroByteArray (12 * (mask.toNat + 1)) = memo
  rw [go_iter ir _ empty _ mask ir.numSlots ir.numSlots 0 p _ memo (by omega)]
  have none_ := fun j h1 h2 => iter_none ir (fun q => decide (callx[q]! ≥ midBase)) empty (fun q => decide (q < ir.numSlots) && ir.getSlot q == IrOpView.empty) mask j h1
    ir.numSlots 0 p (Array.emptyWithCapacity ir.numSlots) memo rfl (Nat.zero_le _) (by omega)
  have size_ := (iter_offs ir (fun q => decide (callx[q]! ≥ midBase)) empty (fun q => decide (q < ir.numSlots) && ir.getSlot q == IrOpView.empty) mask
    ir.numSlots 0 p (Array.emptyWithCapacity ir.numSlots) memo).1
  have G := fun W h1 h2 => midGroups_eq ir seeds (fun q => decide (callx[q]! ≥ midBase)) empty mask W (fun q => decide (q < ir.numSlots) && ir.getSlot q == IrOpView.empty) hz hn hm h1 ((ir.numSlots + 255) / 256) 0 p
    (ByteArray.emptyWithCapacity (512 * ((ir.numSlots + 255) / 256))) (Array.emptyWithCapacity ((ir.numSlots + 255) / 256)) memo
    (Array.emptyWithCapacity ir.numSlots) (by omega) (fun _ => rfl) h2
  simp only [Nat.zero_mul, Nat.sub_zero] at G
  generalize iter ir (fun q => decide (callx[q]! ≥ midBase)) empty (fun q => decide (q < ir.numSlots) && ir.getSlot q == IrOpView.empty) mask
    ir.numSlots 0 p (Array.emptyWithCapacity ir.numSlots) memo = R at none_ size_ G ⊢
  have G := G (fun j => if j < ir.numSlots then wordOf (seedAt seeds j) R.1.2[j]! else 0x40000000 ||| empty) (fun j hj => ite_eq_right (by omega))
    (fun j _ hj => ite_eq_left hj)
  rw [G]
  refine Prod.ext rfl ?_
  funext doors b
  refine pcTableFrom_eq ir.numSlots _ (fun j => if j < ir.numSlots then wordOf (seedAt seeds j) R.1.2[j]! else 0x40000000 ||| empty) doors _ _ (fun j => ?_) (fun j hj => ?_) b
  · by_cases hj : j < ir.numSlots
    · rw [ite_eq_left hj, ite_eq_left hj, at_ j hj]
      have m := hm j hj
      unfold inside at m
      rw [at_ j hj] at m
      have f := fg j hj
      by_cases e : seeds[j]! = 0
      · rw [e, show wordOf 0 R.1.2[j]! = 0x40000000 ||| R.1.2[j]! from rfl]
        unfold labelOf
        rw [ite_eq_left (index_word _)]
        by_cases g : j < ir.numSlots ∧ ir.isLeader j = false ∧ (ir.getSlot j == .empty) = false
        · rw [ite_eq_left g] at f
          rw [f]
          unfold pcCellWord
          rw [ite_eq_right (by simp [midBase]), ite_eq_right (by omega)]
          dsimp only
          rw [Nat.add_sub_cancel_left, ite_eq_left (by rw [size_]; show j < 0 + ir.numSlots; omega)]
        · rw [ite_eq_right g, e] at f
          have := none_ j (by rw [f]; rfl) (by omega)
          rw [f, this]; rfl
      · have hb := z2 j e
        rw [ite_eq_right (fun g => by rw [hb.2] at g; exact absurd g.2.1 (by decide))] at f
        rw [f]
        generalize seeds[j]! = s at e hb
        have hw : (s - 1).toUInt32.toNat = s - 1 := Nat.mod_eq_of_lt (by omega)
        have cell : pcCellWord hs.size doors empty R.1.2 j s = doors[s - 1]! &&& 0x3fffffff := by
          unfold pcCellWord
          rw [ite_eq_right (show ¬ (s == 0) = true by simpa using e), ite_eq_left (show s < midBase by unfold midBase; omega)]
          dsimp only
          rw [ite_eq_left (show s - 1 < hs.size by omega)]
        have word : wordOf s R.1.2[j]! = (s - 1).toUInt32 := by
          unfold wordOf
          rw [ite_eq_right (show ¬ (s == 0) = true by simpa using e)]
        rw [cell, word]
        unfold labelOf
        rw [ite_eq_right (show ¬ (s - 1).toUInt32 ≥ 0x40000000 by rw [ge_iff_le, UInt32.le_iff_toNat_le, hw]; show ¬ 2 ^ 30 ≤ _; omega), hw]
    · rw [ite_eq_right hj, ite_eq_right hj]
      unfold labelOf
      rw [ite_eq_left (index_word _)]; rfl
  · exact pack_spec _ ((ir.numSlots + 255) / 256) 0 _ _ rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) j (by omega)

/-- The table for the blocks of `hs`, in one walk where the numbers fit. -/
@[inline] def midOf (ir : PackedIrProg) (hs : Array Header) : MidTable :=
  if ir.numSlots < 0x80000000 && 16 * ir.numSlots ≤ ir.slots.size && hs.size < 0x40000000 then midFast ir (seedsOf ir hs) else midTable ir hs.size (table ir hs)

theorem midOf_eq (ir : PackedIrProg) (hs : Array Header) : midOf ir hs = midTable ir hs.size (table ir hs) := by
  unfold midOf
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact midFast_eq ir hs h.1.1 h.1.2 h.2
  · rfl

#trjitt_verify_axioms midOf_eq

end Trjitt.Backend.X64Emit
