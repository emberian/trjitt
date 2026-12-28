import Trjitt.Ir.FrameWindowOps

/-! # Frame accesses and window runs in one walk over the slab

The pass behind `lowerCfgBlocks` (Full, by the blocks of the CFG) and `lowerLeaderBlocks` (Quick, by leaders). Accesses to the frame through
`r10` become frame operations. The others are gathered into runs of one base register, and every run is given one of two windows.

One loop walks all blocks with `UInt32` cursors over the bare slab. It allocates one table, at the first access that could use a window, and
keeps it for all blocks. The table is only a heuristic's notebook: what makes a rewrite right is checked at the slot that is written, and
`LowerInv` carries it. So nothing has to be proved about the table. -/
namespace Trjitt.Ir.FusedPipeline

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.Ir
open Trjitt.Ir.SlabCursor

/-! ## The table of runs and candidates

Words of 32 bits: the number of runs at 0, the number of candidates at 4, the open run of each register from 8 on, and from 64 on records of
32 bytes. Record `i` holds run `i` (first slot, last slot, least offset, greatest end, accesses, window) and candidate `i` (slot, run). There
are never more runs than candidates. -/

@[inline] private def rd (t : ByteArray) (pos : UInt32) : UInt32 := baReadU32LE t pos.toNat
@[inline] private def wr (t : ByteArray) (pos v : UInt32) : ByteArray := baWriteU32LE t pos.toNat v
@[inline] private def recAt (i : UInt32) : UInt32 := (64 : UInt32) + (i <<< (5 : UInt32))
@[inline] private def noRun : UInt32 := 0xFFFFFFFF

/-- Room for 64 records at first, then twice as many. The size comes from an argument, so that no shared constant is written to. -/
@[noinline] private def growTable (t : ByteArray) : ByteArray :=
  if t.size == 0 then zeroByteArray (t.size + 64 + 32 * 64) else t ++ zeroByteArray t.size

/-- The least offset as an `Int32`, minus the bytes of an access of width code `w`. -/
@[inline] def negWidth (w : UInt8) : Int16 := match w with | 0 => -1 | 1 => -2 | 2 => -4 | _ => -8

/-- Candidate `nc` is the access at `pc` of run `rid`. -/
@[inline] private def addCandidate (t : ByteArray) (nc pc rid : UInt32) : ByteArray :=
  wr (wr (wr t (recAt nc + 24) pc) (recAt nc + 28) rid) 4 (nc + 1)

/-- A new run of register `base` begins at `pc`. -/
@[noinline] private def openRun (t : ByteArray) (nc pc : UInt32) (base : UInt8) (lo hi : Int32) : ByteArray :=
  let rid := rd t 0
  let r := recAt rid
  let t := wr (wr (wr (wr (wr t r pc) (r + 4) pc) (r + 8) lo.toUInt32) (r + 12) hi.toUInt32) (r + 16) 1
  addCandidate (wr (wr t ((8 : UInt32) + (base.toUInt32 <<< (2 : UInt32))) rid) 0 (rid + 1)) nc pc rid

/-- The access at `pc`, `off` from register `base`, extends the open run of `base` (`isOpen`), or begins one where the span would exceed
    what one check covers. -/
@[noinline] private def recordAccess (t : ByteArray) (isOpen : Bool) (pc : UInt32) (base w : UInt8) (off : Int16) : ByteArray :=
  let nc := rd t 4
  let t := if (recAt nc + 32).toNat ≤ t.size then t else growTable t
  let lo := off.toInt32
  let hi := lo - (negWidth w).toInt32
  if isOpen then
    let rid := rd t ((8 : UInt32) + (base.toUInt32 <<< (2 : UInt32)))
    let r := recAt rid
    let lo0 := Int32.ofUInt32 (rd t (r + 8))
    let hi0 := Int32.ofUInt32 (rd t (r + 12))
    let lo1 := if lo < lo0 then lo else lo0
    let hi1 := if hi > hi0 then hi else hi0
    if hi1 - lo1 ≤ 256 then
      -- Read before the writes: a read behind them would keep a second reference, and the table would be copied.
      let count := rd t (r + 16) + 1
      let t := wr (wr (wr (wr t (r + 4) pc) (r + 8) lo1.toUInt32) (r + 12) hi1.toUInt32) (r + 16) count
      addCandidate t nc pc rid
    else openRun t nc pc base lo hi
  else openRun t nc pc base lo hi

/-- Gives every run a window. A free window is taken; where both are in use, the run with fewer accesses loses its window from here on (the
    older of two equals), so that a short run does not starve a long one. `r0` and `r1` are the runs that hold the windows now. -/
@[noinline] private def assignWindows (nr : UInt32) (i r0 r1 : UInt32) (t : ByteArray) : ByteArray :=
  if h : i < nr then
    let first := rd t (recAt i)
    let zero := r0 == noRun || rd t (recAt r0 + 4) < first ||
      (!(r1 == noRun || rd t (recAt r1 + 4) < first) &&
        (let c0 := rd t (recAt r0 + 16)
         let c1 := rd t (recAt r1 + 16)
         c0 < c1 || (c0 == c1 && rd t (recAt r0) ≤ rd t (recAt r1))))
    if zero then assignWindows nr (i + 1) i r1 (wr t (recAt i + 20) 0)
    else assignWindows nr (i + 1) r0 i (wr t (recAt i + 20) 1)
  else t
termination_by nr.toNat - i.toNat
decreasing_by all_goals
  have := UInt32.lt_iff_toNat_lt.mp h
  have := nr.toNat_lt
  rw [u32_add_toNat (by show i.toNat + 1 < 2 ^ 32; omega), show (1 : UInt32).toNat = 1 from rfl]; omega

/-- Rewrites the candidates from `i` on through the windows of their runs. -/
@[noinline] private def rewriteCandidates {p : PackedIrProg} (mprot prot : BitSet) (hprot : prot = mprot) (hsz : p.slots.size = 16 * p.numSlots) (n : UInt32)
    (hn : n.toNat = p.numSlots) (hn27 : n.toNat < 2 ^ 27) (t : ByteArray) (nc i : UInt32) (s : Lowered p mprot) : Lowered p mprot :=
  if h : i < nc then
    let pc := rd t (recAt i + 24)
    let r := recAt (rd t (recAt i + 28))
    if hc : pc < n ∧ testU32 prot pc = false then
      have hlt := UInt32.lt_iff_toNat_lt.mp hc.1
      rewriteCandidates mprot prot hprot hsz n hn hn27 t nc (i + 1)
        (lowerWin hsz s (pc <<< 4) pc.toNat (u32_shl4_toNat (by omega)) (hn ▸ hlt) (by rw [← hprot, ← testU32_eq]; exact hc.2)
          (if rd t (r + 20) == 0 then 0 else 1) (by split <;> decide) (Int32.ofUInt32 (rd t (r + 8))))
    else rewriteCandidates mprot prot hprot hsz n hn hn27 t nc (i + 1) s
  else s
termination_by nc.toNat - i.toNat
decreasing_by all_goals
  have := UInt32.lt_iff_toNat_lt.mp h
  have := nc.toNat_lt
  rw [u32_add_toNat (by show i.toNat + 1 < 2 ^ 32; omega), show (1 : UInt32).toNat = 1 from rfl]; omega

/-! ## Where blocks begin and end -/

/-- Byte `pos`, or 0 behind the end. -/
@[inline] private def byteAt (s : ByteArray) (pos : UInt32) : UInt8 :=
  if h : pos.toNat < s.size then s.uget pos.toUSize (by rw [u32_toUSize_toNat]; exact h) else 0

/-- A compare group ends in a conditional or a return. Keep its one
    or two input pointers live until the branch. -/
@[inline] private def compareEnd (tag : UInt8) : Bool :=
  (11 ≤ tag && tag ≤ 14) || tag == 18

/-- Match complete load/compare groups. A shared minimum on an unrelated
    path can turn an exact singleton into a slow replay at a join. Public
    leaders stay in the program and the backend independently checks each
    private fallthrough before bypassing any probe. -/
@[noinline] def quickLoadContinuation (leaders : BitSet) (slots : ByteArray) (pc : UInt32) : Bool :=
  let i := pc <<< 4
  if pc < 2 || (i + 32).toNat > slots.size || byteAt slots i != 7 then false else
  let branch := byteAt slots (i - 16)
  let last := i - 32
  if branch < 11 || branch > 14 || byteAt slots last != 7 then false else
  let a := byteAt slots (last + 3)
  let b := byteAt slots (i + 3)
  if a ≥ 10 || b ≥ 10 then false else
  if testU32 leaders (pc - 2) then
    a == b && byteAt slots (last + 2) != a && byteAt slots (i + 2) != a && compareEnd (byteAt slots (i + 16))
  else
    let first := i - 48
    if pc < 3 || (i + 48).toNat > slots.size || !testU32 leaders (pc - 3) || byteAt slots first != 7 || byteAt slots (i + 16) != 7 ||
        !compareEnd (byteAt slots (i + 32)) then false else
    let c := byteAt slots (first + 3)
    let d := byteAt slots (i + 19)
    if c ≥ 10 || c == a || !((c == b && a == d) || (a == b && c == d)) then false else
    let d0 := byteAt slots (first + 2)
    let d1 := byteAt slots (last + 2)
    let d2 := byteAt slots (i + 2)
    let d3 := byteAt slots (i + 18)
    d0 != a && d0 != c && d1 != a && d1 != c && d2 != a && d2 != c && d3 != a && d3 != c

/-- The first leader from `pc` on that begins a group, or `n`. Eight slots without a leader are passed over at once. -/
@[noinline] def nextGroup (leaders : BitSet) (slots : ByteArray) (n pc : UInt32) (hn : n.toNat < 2 ^ 27) : UInt32 :=
  if h : pc < n then
    let bits := byteAt leaders.bytes (pc >>> 3) >>> (pc &&& 7).toUInt8
    if bits == 0 then nextGroup leaders slots n (pc + (8 - (pc &&& 7))) hn
    else if bits &&& 1 == 1 && !quickLoadContinuation leaders slots pc then pc
    else nextGroup leaders slots n (pc + 1) hn
  else n
termination_by n.toNat - pc.toNat
decreasing_by
  · have := UInt32.lt_iff_toNat_lt.mp h
    have h7 := u32_and7 pc
    have : (8 - (pc &&& 7)).toNat = 8 - pc.toNat % 8 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h7]; show _ ≤ 8; omega)), h7]; rfl
    rw [u32_add_toNat (by omega)]; omega
  · have := UInt32.lt_iff_toNat_lt.mp h
    rw [u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega), show (1 : UInt32).toNat = 1 from rfl]; omega

/-- What names the blocks: the CFG's lists, or the leaders. A block is numbered by its place in the lists, or by its first slot. -/
inductive BlockSource where
  | cfg (starts ends : Array UInt32)
  | leaders (bits : BitSet)

@[noinline] private def BlockSource.start (src : BlockSource) (b : UInt32) : UInt32 :=
  match src with | .cfg starts _ => starts[b.toNat]! | .leaders _ => b

@[noinline] private def BlockSource.stop (src : BlockSource) (slots : ByteArray) (n b : UInt32) (hn : n.toNat < 2 ^ 27) : UInt32 :=
  match src with | .cfg _ ends => ends[b.toNat]! | .leaders bits => nextGroup bits slots n (b + 1) hn

@[inline] private def BlockSource.next (src : BlockSource) (b stop : UInt32) : UInt32 :=
  match src with | .cfg _ _ => b + 1 | .leaders _ => stop

/-! ## The walk -/

/-- The least offset of a frame access. With frames that the program moves by hand no offset is both at least this and negative. -/
@[noinline] def frameMin (version : Version) (cfg : AgaveConfig) : Int16 :=
  if version.manualStackFrameBump then 32767
  else if cfg.stackFrameSize ≥ 32768 then -32768 else Int16.ofInt (-(cfg.stackFrameSize : Int))

private theorem negWidth_toInt (w : UInt8) : (negWidth w).toInt = -((memWidthOfU8 w).bytes.toNat : Int) := by
  unfold negWidth memWidthOfU8
  split <;> first | rfl | (split <;> first | contradiction | rfl)

theorem inFrame_of_min {p : PackedIrProg} {lo : UInt64} (h1 : frameMin p.version p.cfg ≤ fusedOff lo) (h2 : fusedOff lo ≤ negWidth (IrOpView.byte1 lo)) :
    InFrame p lo := by
  have h1 := Int16.le_iff_toInt_le.mp h1
  have h2 := Int16.le_iff_toInt_le.mp h2
  rw [negWidth_toInt] at h2
  unfold frameMin at h1
  unfold InFrame fusedW
  have hpos : 0 < (memWidthOfU8 (IrOpView.byte1 lo)).bytes.toNat := by unfold memWidthOfU8; split <;> decide
  split at h1
  · rw [show (32767 : Int16).toInt = 32767 from rfl] at h1; omega
  · rename_i hm
    refine ⟨by simpa using hm, ?_, by omega⟩
    split at h1
    · have := (fusedOff lo).le_toInt; omega
    · rw [Int16.toInt_ofInt_of_le (by omega) (by omega)] at h1; exact h1

/-- The operations of no run of cases: how many slots to go on, and in the low half the registers whose runs stay open. -/
@[noinline] private def coldStep (s : ByteArray) (pos : UInt32) : UInt32 :=
  let op := IrOpView.decodeSlot (baReadU64LE s pos.toNat) (baReadU64LE s (pos.toNat + 8))
  let keep : UInt16 := if op.isBlockTerminator then 0 else
    match op with
    | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ => ~~~(IrOpView.regBit dst)
    | .frameBump _ => ~~~(IrOpView.regBit 10)
    | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
      match kind with
      | .u128Add | .u128Sub => ~~~(IrOpView.regBit r0 ||| IrOpView.regBit r1)
      | .winLoadPair64 => ~~~(IrOpView.regBit r1 ||| IrOpView.regBit r2)
      | .pubkeyEqBranch | .winStorePair64 => 0xFFFF
      | _ => ~~~(IrOpView.regBit r0)
    | _ => 0xFFFF
  (op.slotSpan.toUInt32 - 1) <<< 16 ||| keep.toUInt32

/-- The bit of register `r`. -/
@[inline] private def bitOf (r : UInt8) : UInt16 := (1 : UInt16) <<< r.toUInt16

/-- What stays the same during a walk: the slots, the blocks, and what the version and the configuration allow. -/
private structure Walk (p : PackedIrProg) (mprot : BitSet) where
  n       : UInt32
  count   : UInt32
  least   : Int16
  manual  : Bool
  r10Win  : Bool
  prot    : BitSet
  src     : BlockSource
  protEq  : prot = mprot
  size    : p.slots.size = 16 * p.numSlots
  nEq     : n.toNat = p.numSlots
  small   : n.toNat < 2 ^ 27
  countLe : count.toNat ≤ n.toNat
  leastEq : least = frameMin p.version p.cfg
  manEq   : manual = p.version.manualStackFrameBump

private theorem Walk.pos {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) {cur : UInt32} (h : cur < W.n) :
    (cur <<< 4).toNat = 16 * cur.toNat ∧ cur.toNat < p.numSlots := by
  have h := UInt32.lt_iff_toNat_lt.mp h
  have h1 := W.small
  exact ⟨u32_shl4_toNat (by omega), W.nEq ▸ h⟩

private theorem Walk.slab {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) (s : Lowered p mprot) : s.1.size = 16 * W.n.toNat := by
  rw [s.2.size, W.size, W.nEq]

private theorem Walk.unprot {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) {cur : UInt32} {a : Bool}
    (h : (a && !testU32 W.prot cur) = true) : mprot.test cur.toNat = false := by
  rw [testU32_eq, W.protEq] at h
  simpa using (Bool.and_eq_true_iff.mp h).2

/-- How far a walk still has to go. -/
private def left (n b endPc cur : UInt32) : Nat := (n.toNat - b.toNat) * 2 ^ 32 + (endPc.toNat - cur.toNat)

private theorem step_lt {n b endPc cur k : UInt32} (hc : cur < endPc) (hn : n.toNat < 2 ^ 27) (he : endPc ≤ n) (hk : k.toNat < 2 ^ 16) :
    left n b endPc (cur + 1 + k) < left n b endPc cur := by
  have h := UInt32.lt_iff_toNat_lt.mp hc
  have he := UInt32.le_iff_toNat_le.mp he
  have h1 : (cur + 1).toNat = cur.toNat + 1 := u32_add_toNat (by show cur.toNat + 1 < 2 ^ 32; omega)
  unfold left
  rw [u32_add_toNat (by omega), h1]; omega

private theorem block_lt {n b b' c endPc cur stop start : UInt32} (hb : b < c) (hc : c.toNat ≤ n.toNat) (hb' : b < b') :
    left n b' stop start < left n b endPc cur := by
  have h1 := UInt32.lt_iff_toNat_lt.mp hb
  have h2 := UInt32.lt_iff_toNat_lt.mp hb'
  have h3 := stop.toNat_lt
  unfold left
  omega

private theorem shr16_lt (k : UInt32) : (k >>> (16 : UInt32)).toNat < 2 ^ 16 := by
  have := k.toNat_lt
  rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]
  omega

/-- The end of a block, not behind the last slot. -/
@[inline] private def Walk.stop {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) (slots : ByteArray) (b : UInt32) : {e : UInt32 // e ≤ W.n} :=
  let e := W.src.stop slots W.n b W.small
  if h : e ≤ W.n then ⟨e, h⟩ else ⟨W.n, UInt32.le_refl _⟩

/-- Whether the access `lo` at `cur` lies in the frame and may be written. -/
@[inline] private def Walk.framed {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) (base : UInt8) (lo : UInt64) (cur : UInt32) : Bool :=
  (base == 10 && W.least ≤ fusedOff lo && fusedOff lo ≤ negWidth (IrOpView.byte1 lo)) && !testU32 W.prot cur

private theorem Walk.framed_in {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) {base : UInt8} {lo : UInt64} {cur : UInt32}
    (h : W.framed base lo cur = true) : InFrame p lo := by
  unfold Walk.framed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact inFrame_of_min (W.leastEq ▸ h.1.1.2) h.1.2

/-- Walks the block `[cur, endPc)`, and then those from number `b` on. `live` has a bit for each register whose run is open. -/
private def lowerLoop {p : PackedIrProg} {mprot : BitSet} (W : Walk p mprot) (b endPc cur : UInt32) (he : endPc ≤ W.n) (live : UInt16)
    (t : ByteArray) (s : Lowered p mprot) : Lowered p mprot :=
  if hc : cur < endPc then
    have hcur : cur < W.n := UInt32.lt_of_lt_of_le hc he
    let tag := s.1.uget (cur <<< 4 + 0).toUSize (slot_byte_lt hcur W.small (W.slab s) (by decide))
    if tag - 1 < 6 then
      let dst := s.1.uget (cur <<< 4 + 2).toUSize (slot_byte_lt hcur W.small (W.slab s) (by decide))
      if hb : W.manual = true ∧ ((tag == 1 && dst == 10) && !testU32 W.prot cur) = true then
        lowerLoop W b endPc (cur + 1 + 0) he (live &&& ~~~(bitOf dst)) t
          (lowerBump W.size (W.manEq ▸ hb.1) s (cur <<< 4) cur.toNat (W.pos hcur).1 (W.pos hcur).2 (W.unprot hb.2))
      else lowerLoop W b endPc (cur + 1 + (if tag == 6 then 1 else 0)) he (live &&& ~~~(bitOf dst)) t s
    else if tag - 7 < 3 then
      let lo := baReadU64LE s.1 (cur <<< 4).toNat
      let base := if tag == 7 then IrOpView.byte3 lo else IrOpView.byte2 lo
      let gone := if tag == 7 then bitOf (IrOpView.byte2 lo) else 0
      if hf : W.framed base lo cur = true then
        lowerLoop W b endPc (cur + 1 + 0) he (live &&& ~~~gone) t
          (lowerFrame W.size s (cur <<< 4) cur.toNat (W.pos hcur).1 (W.pos hcur).2 (W.unprot hf) ((W.pos hcur).1 ▸ W.framed_in hf))
      else if (base < 10 || (base == 10 && W.r10Win)) && !testU32 W.prot cur then
        lowerLoop W b endPc (cur + 1 + 0) he ((live ||| bitOf base) &&& ~~~gone)
          (recordAccess t (live &&& bitOf base != 0) cur base (IrOpView.byte1 lo) (fusedOff lo)) s
      else lowerLoop W b endPc (cur + 1 + 0) he (live &&& ~~~gone) t s
    else if tag - 10 < 9 then
      -- A conditional inside a group preserves all bases. Calls and jumps close all runs.
      lowerLoop W b endPc (cur + 1 + 0) he (if tag - 11 < 4 then live else 0) t s
    else
      let k := coldStep s.1 (cur <<< 4)
      lowerLoop W b endPc (cur + 1 + (k >>> (16 : UInt32))) he (live &&& k.toUInt16) t s
  else
    let flush := rd t 4 != 0
    let t := if flush then assignWindows (rd t 0) 0 noRun noRun t else t
    let s := if flush then rewriteCandidates mprot W.prot W.protEq W.size W.n W.nEq W.small t (rd t 4) 0 s else s
    let t := if flush then baWriteU64LE t 0 0 else t
    if hb : b < W.count then
      let e := W.stop s.1 b
      if hb' : b < W.src.next b e.1 then lowerLoop W (W.src.next b e.1) e.1 (W.src.start b) e.2 0 t s
      else s
    else s
termination_by left W.n b endPc cur
decreasing_by
  · exact step_lt hc W.small he (by decide)
  · exact step_lt hc W.small he (by split <;> decide)
  · exact step_lt hc W.small he (by decide)
  · exact step_lt hc W.small he (by decide)
  · exact step_lt hc W.small he (by decide)
  · exact step_lt hc W.small he (by decide)
  · exact step_lt hc W.small he (shr16_lt _)
  · exact block_lt hb W.countLe hb'

/-- A program with its frame accesses and runs lowered, and what that keeps. -/
structure FusedFrameWinAcc (p : PackedIrProg) (mprot : BitSet) where
  prog       : PackedIrProg
  hdr        : ProgHeaderEq prog p
  emptyEq    : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRel    : ∀ q < p.numSlots, FusedFrameWinSlotRel (prog.getSlot q) (p.getSlot q)
  frameOk    : ∀ q, prog.getSlot q = p.getSlot q ∨ FrameOpOk p.version p.cfg (prog.getSlot q)

/-- The program around a finished slab. -/
@[inline] private def FusedFrameWinAcc.of {version : Version} {cfg : AgaveConfig} {entryPc numSlots : Nat} {slots : ByteArray} {leaders : BitSet}
    {rawText : ByteArray} {mprot : BitSet} (s : Lowered ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ mprot) :
    FusedFrameWinAcc ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ mprot :=
  ⟨⟨version, cfg, entryPc, numSlots, s.1, leaders, rawText⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, s.2.size⟩, s.2.emptyEq, s.2.macroTails, s.2.slotRel,
    s.2.frameOk⟩

/-- Nothing lowered. -/
@[inline] private def FusedFrameWinAcc.none (p : PackedIrProg) (mprot : BitSet) : FusedFrameWinAcc p mprot :=
  ⟨p, .refl p, fun _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl, fun _ => .inl rfl⟩

/-- Lowers the blocks from number `first` up to `count`. The slab is taken out of the program, so that it has one owner. -/
@[inline] private def lowerFrom (p : PackedIrProg) (mprot : BitSet) (hsz : p.slots.size = 16 * p.numSlots) (src : BlockSource)
    (first count : UInt32) (hcn : count.toNat ≤ p.numSlots) (hn27 : p.numSlots < 2 ^ 27) : FusedFrameWinAcc p mprot :=
  match p with
  | ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ =>
    have hn : numSlots.toUInt32.toNat = numSlots := toUInt32_toNat hn27
    .of (lowerLoop (p := ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩) (mprot := mprot)
      { n := numSlots.toUInt32, count, least := frameMin version cfg, manual := version.manualStackFrameBump, r10Win := !cfg.enableStackFrameGaps
        prot := mprot, src, protEq := rfl, size := hsz, nEq := hn, small := by rw [hn]; exact hn27, countLe := by rw [hn]; exact hcn
        leastEq := rfl, manEq := rfl } first 0 0 UInt32.zero_le 0 .empty ⟨slots, LowerInv.refl _ mprot⟩)

/-- Lowers the blocks that the lists name. -/
@[noinline] def lowerCfgBlocks (p : PackedIrProg) (starts ends : Array UInt32) (count : Nat) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) : FusedFrameWinAcc p mprot :=
  if h : p.numSlots < 2 ^ 27 ∧ count.toUInt32.toNat ≤ p.numSlots then
    lowerFrom p mprot hsz (.cfg starts ends) 0 count.toUInt32 h.2 h.1
  else .none p mprot

/-- Lowers each group up to the next independent leader. What lies before the first leader stays. -/
@[noinline] def lowerLeaderBlocks (p : PackedIrProg) (mprot : BitSet) (hsz : p.slots.size = 16 * p.numSlots) : FusedFrameWinAcc p mprot :=
  if h : p.numSlots < 2 ^ 27 then
    let n := p.numSlots.toUInt32
    have hn : n.toNat = p.numSlots := toUInt32_toNat h
    lowerFrom p mprot hsz (.leaders p.leaders) (nextGroup p.leaders p.slots n 0 (by rw [hn]; exact h)) n (by rw [hn]; exact Nat.le_refl _) h
  else .none p mprot

#trjitt_verify_axioms lowerCfgBlocks
#trjitt_verify_axioms lowerLeaderBlocks

end Trjitt.Ir.FusedPipeline
