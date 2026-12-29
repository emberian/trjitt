import Trjitt.Ir.OptPreset
import Trjitt.Ir.FrontWalk
import Trjitt.LegacyRegistry
import Trjitt.Backend.X64Lazy
import Trjitt.Tactics.OpenPrivate

/-!
# From the text to the lowered slots of Quick, in two walks

`mark` checks the text, resolves the calls of the old versions, and marks the starts of blocks. `lower` reads the text again, with all marks known, and
writes each slot once, as Quick's passes leave it: accesses through copies of `r10` folded, frame accesses and windows lowered, macros fused.
-/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

-- Both sides have one type, so that a literal takes it.
local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-! ## Places -/

theorem at_lt {s : Nat} {i k : USize} (h : i.toNat + k.toNat < s) : (i + k).toNat < s := by
  rw [USize.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem lit (k : Nat) (h : k < 256) : (USize.ofNat k).toNat = k := by
  have : 2 ^ 32 ≤ USize.size := USize.le_size
  exact USize.toNat_ofNat_of_lt' (by omega)

theorem shl3 {pc : UInt32} (h : pc.toNat < 2 ^ 27) : (pc ◁ 3).toNat = 8 * pc.toNat := by
  show (pc <<< 3).toNat = _
  rw [UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem opc4 (opc : UInt8) (k : UInt32) (hk : k.toNat < 4) : ((opc.toUInt32 ◁ 2) + k).toUSize.toNat = 4 * opc.toNat + k.toNat := by
  have := opc.toNat_lt
  have e : (opc.toUInt32 ◁ 2).toNat = 4 * opc.toNat := by
    show (opc.toUInt32 <<< 2).toNat = _
    rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftLeft_eq, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]; omega
  rw [u32_toUSize_toNat, u32_add_toNat (by omega), e]

/-- Byte `k` of the instruction at `pc`. -/
theorem text_at {text : ByteArray} {n pc k : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27) (ht : text.size = 8 * n.toNat) (hk : k.toNat ≤ 8) :
    ((pc ◁ 3) + k).toUSize.toNat = 8 * pc.toNat + k.toNat ∧ 8 * pc.toNat + 8 ≤ text.size := by
  have := UInt32.lt_iff_toNat_lt.mp h
  rw [u32_toUSize_toNat, u32_add_toNat (by rw [shl3 (by omega)]; omega), shl3 (by omega)]; omega

theorem slot_at {slots : ByteArray} {n pc k : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27) (hs : 16 * n.toNat ≤ slots.size) (hk : k.toNat ≤ 16) :
    ((pc ◁ 4) + k).toUSize.toNat = 16 * pc.toNat + k.toNat ∧ 16 * pc.toNat + 16 ≤ slots.size := by
  have := UInt32.lt_iff_toNat_lt.mp h
  have e : (pc ◁ 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
  rw [u32_toUSize_toNat, u32_add_toNat (by omega), e]; omega

theorem step_lt {n pc k : UInt32} (h : pc < n) (hn : n.toNat ≤ 2 ^ 31) (hk : 0 < k.toNat) (hk' : k.toNat ≤ 32) :
    n.toNat - (pc + k).toNat < n.toNat - pc.toNat := by
  have := UInt32.lt_iff_toNat_lt.mp h
  rw [u32_add_toNat (by omega)]; omega

/-! ## Words of the slabs -/

/-- Byte `i`, or 0 behind the end. -/
@[inline] def byteAt (b : ByteArray) (i : UInt32) : UInt8 := if h : i.toNat < b.size then b.uget i.toUSize (by rw [u32_toUSize_toNat]; exact h) else 0

/-! Two and four bytes whose place is known to lie inside, read byte by byte: the C compiler makes one load of them. -/
@[inline] def rd2 (b : ByteArray) (i : USize) (h : i.toNat + 2 ≤ b.size) : UInt16 :=
  (b.uget i (by omega)).toUInt16 ||| ((b.uget (i + 1) (at_lt (by rw [show (1 : USize).toNat = 1 from lit 1 (by decide)]; omega))).toUInt16 ◁ 8)
@[inline] def rd4 (b : ByteArray) (i : USize) (h : i.toNat + 4 ≤ b.size) : UInt32 :=
  (b.uget i (by omega)).toUInt32 ||| ((b.uget (i + 1) (at_lt (by rw [show (1 : USize).toNat = 1 from lit 1 (by decide)]; omega))).toUInt32 ◁ 8) |||
    ((b.uget (i + 2) (at_lt (by rw [show (2 : USize).toNat = 2 from lit 2 (by decide)]; omega))).toUInt32 ◁ 16) |||
    ((b.uget (i + 3) (at_lt (by rw [show (3 : USize).toNat = 3 from lit 3 (by decide)]; omega))).toUInt32 ◁ 24)

/-- The text and the slot `pc` in it. -/
structure In (text : ByteArray) (n pc : UInt32) : Prop where
  lt : pc < n
  small : n.toNat < 2 ^ 27
  size : text.size = 8 * n.toNat

/-- The opcode, the registers, the offset and the constant of the instruction at `pc`. -/
@[inline] def opcAt (text : ByteArray) (pc : UInt32) {n : UInt32} (h : In text n pc) : UInt8 :=
  text.uget ((pc ◁ 3) + 0).toUSize (by have := text_at (k := 0) h.lt h.small h.size (by decide); have : (0 : UInt32).toNat = 0 := rfl; omega)
@[inline] def regsAt (text : ByteArray) (pc : UInt32) {n : UInt32} (h : In text n pc) : UInt8 :=
  text.uget ((pc ◁ 3) + 1).toUSize (by have := text_at (k := 1) h.lt h.small h.size (by decide); have : (1 : UInt32).toNat = 1 := rfl; omega)
@[inline] def offAt (text : ByteArray) (pc : UInt32) {n : UInt32} (h : In text n pc) : UInt16 :=
  rd2 text ((pc ◁ 3) + 2).toUSize (by have := text_at (k := 2) h.lt h.small h.size (by decide); have : (2 : UInt32).toNat = 2 := rfl; omega)
@[inline] def immAt (text : ByteArray) (pc : UInt32) {n : UInt32} (h : In text n pc) : UInt32 :=
  rd4 text ((pc ◁ 3) + 4).toUSize (by have := text_at (k := 4) h.lt h.small h.size (by decide); have : (4 : UInt32).toNat = 4 := rfl; omega)
@[inline] def offOr (text : ByteArray) (pc : UInt32) : UInt16 := baReadU16LE text ((pc ◁ 3) + 2).toNat
/-- The same where the slot may lie behind the end: then 0. -/
@[inline] def opcOr (text : ByteArray) (pc : UInt32) : UInt8 := byteAt text (pc ◁ 3)
@[inline] def regsOr (text : ByteArray) (pc : UInt32) : UInt8 := byteAt text ((pc ◁ 3) + 1)
@[inline] def wordAt (text : ByteArray) (pc : UInt32) : UInt64 := baReadU64LE text (pc ◁ 3).toNat
@[inline] def kindOf (tab : ByteArray) (h : tab.size = 1024) (opc : UInt8) : UInt8 :=
  tab.uget ((opc.toUInt32 ◁ 2) + 0).toUSize (by rw [opc4 _ _ (by decide)]; have := opc.toNat_lt; have : (0 : UInt32).toNat = 0 := rfl; omega)
@[inline] def widthOf (tab : ByteArray) (h : tab.size = 1024) (opc : UInt8) : UInt32 :=
  (tab.uget ((opc.toUInt32 ◁ 2) + 1).toUSize (by rw [opc4 _ _ (by decide)]; have := opc.toNat_lt; have : (1 : UInt32).toNat = 1 := rfl; omega)).toUInt32
@[inline] def headOf (tab : ByteArray) (h : tab.size = 1024) (opc : UInt8) : UInt64 :=
  (rd2 tab ((opc.toUInt32 ◁ 2) + 2).toUSize (by rw [opc4 _ _ (by decide)]; have := opc.toNat_lt; have : (2 : UInt32).toNat = 2 := rfl; omega)).toUInt64
@[inline] def bitAt (b : ByteArray) (i : UInt32) : Bool := (byteAt b (i ▷ 3) ▷ (i &&& 7).toUInt8) &&& 1 != 0
@[inline] def orBit (b : ByteArray) (i : UInt32) : ByteArray := setU32 b i
@[inline] def w64 (b : ByteArray) (i : UInt32) (v : UInt64) : ByteArray := baWriteU64LE b i.toNat v
@[inline] def w32 (b : ByteArray) (i v : UInt32) : ByteArray := baWriteU32LE b i.toNat v
@[inline] def r64 (b : ByteArray) (i : UInt32) : UInt64 := baReadU64LE b i.toNat
@[inline] def r32 (b : ByteArray) (i : UInt32) : UInt32 := baReadU32LE b i.toNat

/-! ## The first walk -/

/-! The host's two tables in one: cells of eight bytes, the key and what it names, 1 for a system call and `i + 2` for entry `i` of the functions; 0 is an empty cell.
The first entry of a key stays, and the system calls come first. At least half of the cells are empty. One more cell behind them is not 0 if a key names two
different functions: which of them a call means is then for `LegacyRegistry` to say, whose answer depends on the order of the table. -/

@[inline] def cellOf (mask key : UInt32) : UInt32 := ((key.toUInt64 * 0x9E3779B97F4A7C15) ▷ 37).toUInt32 &&& mask

/-- What `key` names, or 0. -/
def find (tab : ByteArray) (mask key : UInt32) : Nat → UInt32 → UInt32
  | 0, _ => 0
  | fuel + 1, c =>
    let e := r64 tab (c ◁ 3)
    if e == 0 then 0 else if e.toUInt32 == key then (e ▷ 32).toUInt32 else find tab mask key fuel ((c + 1) &&& mask)

def enter (keys : ByteArray) (mask key what : UInt32) : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, tab => tab
  | fuel + 1, c, tab =>
    let e := r64 tab (c ◁ 3)
    if e == 0 then w64 tab (c ◁ 3) (key.toUInt64 ||| (what.toUInt64 ◁ 32))
    else if e.toUInt32 == key then
      let old := (e ▷ 32).toUInt32
      if old < 2 || what < 2 || r32 keys ((old - 2) * 8 + 4) == r32 keys ((what - 2) * 8 + 4) then tab else w64 tab ((mask + 1) ◁ 3) 1
    else enter keys mask key what fuel ((c + 1) &&& mask) tab

/-- Enters the keys that lie `step` bytes apart in `keys`, from number `i` on. They name `1`, or `i + 2` where `named`. -/
def enterAll (keys : ByteArray) (step : UInt32) (named : Bool) (mask count i : UInt32) (tab : ByteArray) : ByteArray :=
  if h : i < count then
    let key := r32 keys (i * step)
    enterAll keys step named mask count (i + 1) (enter keys mask key (if named then i + 2 else 1) (mask.toNat + 1) (cellOf mask key) tab)
  else tab
termination_by count.toNat - i.toNat
decreasing_by exact next_lt ‹_›

/-- The least `2^k - 1` that is at least `m`. -/
@[inline] def maskOver (m : UInt32) : UInt32 :=
  let m := m ||| (m ▷ 1); let m := m ||| (m ▷ 2); let m := m ||| (m ▷ 4); let m := m ||| (m ▷ 8); m ||| (m ▷ 16)

@[noinline] def registry (syscallKeys funcs : ByteArray) : ByteArray :=
  let a := (syscallKeys.size / 4).toUInt32
  let b := (funcs.size / 8).toUInt32
  let mask := maskOver (2 * (a + b) + 1)
  enterAll funcs 8 true mask b 0 (enterAll syscallKeys 4 false mask a 0 (zeroByteArray (8 * (mask.toNat + 2))))

/-- The call `w` at `pc` with its target from the host's tables: a system call, a call of a function, or neither. -/
@[noinline] def resolved (reg funcs : ByteArray) (pc : UInt32) (w : UInt64) : UInt64 :=
  let cleared := w &&& 0xFFFFFFFFFFFF0FFF
  let key := (w ▷ 32).toUInt32
  let mask := (reg.size / 8).toUInt32 - 2
  let what := find reg mask key reg.size (cellOf mask key)
  if what < 2 then cleared else
  let t := r32 funcs ((what - 2) * 8 + 4)
  if t ≤ pc + 0x80000000 then (cleared &&& 0xFFFFFFFF) ||| 0x1000 ||| ((t - pc - 1).toUInt64 ◁ 32) else cleared

/-- The rest of the calls, from `pc` on, of a text that is refused. -/
def resolveRest (wide : Bool) (reg funcs : ByteArray) (n : UInt32) (hn : n.toNat ≤ 2 ^ 31) (pc : UInt32) (text : ByteArray) : ByteArray :=
  if h : pc < n then
    let opc := opcOr text pc
    if opc == 0x85 then resolveRest wide reg funcs n hn (pc + 1) (w64 text (pc ◁ 3) (resolved reg funcs pc (wordAt text pc)))
    else if opc == 0x18 && wide then resolveRest wide reg funcs n hn (pc + 2) text
    else resolveRest wide reg funcs n hn (pc + 1) text
  else text
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact step_lt h hn (by decide) (by decide)

/-- What the first walk leaves. `stop` is the number of slots, or the slot from which on the calls are not resolved. -/
structure Marks where
  text : ByteArray
  lead : ByteArray
  barr : ByteArray
  stop : UInt32
  flags : UInt32
  fine : Bool

/-- `ready`: the calls are resolved already. Flags: 1 calls or indirect calls, 2 system calls, 4 indirect calls. -/
def mark (ver : Version) (ready : Bool) (reg funcs tags : ByteArray) (hg : tags.size = 256) (n : UInt32) (hn : n.toNat < 2 ^ 27) (pc fl : UInt32)
    (text lead barr : ByteArray) (ht : text.size = 8 * n.toNat) : Marks :=
  if h : pc < n then
    have here : In text n pc := ⟨h, hn, ht⟩
    let opc := opcAt text pc here
    let kind := tags.uget opc.toUInt32.toUSize (by rw [u32_toUSize_toNat, UInt8.toNat_toUInt32]; have := opc.toNat_lt; omega)
    let regs := regsAt text pc here
    if kind - 5 < 2 && regs &&& 15 < 10 && regs < 0xb0 then mark ver ready reg funcs tags hg n hn (pc + 1) fl text lead barr ht
    else
      let w := wordAt text pc
      if kind == 7 then
        let dest := pc + 1 + (Int16.ofUInt16 (w ▷ 16).toUInt16).toInt32.toUInt32
        if regs &&& 15 < 10 && regs < 0xb0 && dest < n then
          if byteAt text (dest ◁ 3) == 0 then ⟨text, lead, barr, pc, fl, false⟩
          else
            let lead := orBit lead dest
            let barr := orBit barr dest
            mark ver ready reg funcs tags hg n hn (pc + 1) fl text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
        else ⟨text, lead, barr, pc, fl, false⟩
      else if kind == 1 then
        if ver.staticSyscalls then
          if regs &&& 15 < 10 && regs < 0xb0 then
            if regs ▷ 4 == 1 then
              let dest := pc + 1 + (w ▷ 32).toUInt32
              if dest < n then
                if byteAt text (dest ◁ 3) == 0 then ⟨text, lead, barr, pc, fl, false⟩
                else
                  let lead := orBit lead dest
                  let barr := orBit barr dest
                  mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 1) text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
              else mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 1) text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
            else if regs ▷ 4 == 0 then
              mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 2) text (if pc + 1 < n then orBit lead (pc + 1) else lead) (if pc + 1 < n then orBit barr (pc + 1) else barr) ht
            else mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 1) text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
          else ⟨text, lead, barr, pc, fl, false⟩
        else
          let v := if ready then w else resolved reg funcs pc w
          let text' := if v == w then text else w64 text (pc ◁ 3) v
          have ht : text'.size = 8 * n.toNat := by show (if _ then _ else _ : ByteArray).size = _; split <;> simp [w64, baWriteU64LE_size, ht]
          let text := text'
          let regs := (v ▷ 8).toUInt8
          if regs &&& 15 < 10 && regs < 0xb0 then
            if regs ▷ 4 == 1 then
              let dest := pc + 1 + (v ▷ 32).toUInt32
              if dest < n then
                if byteAt text (dest ◁ 3) == 0 then ⟨text, lead, barr, pc + 1, fl, false⟩
                else
                  let lead := orBit lead dest
                  let barr := orBit barr dest
                  mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 1) text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
              else ⟨text, lead, barr, pc + 1, fl, false⟩
            else mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 2) text (if pc + 1 < n then orBit lead (pc + 1) else lead) (if pc + 1 < n then orBit barr (pc + 1) else barr) ht
          else ⟨text, lead, barr, pc + 1, fl, false⟩
      else
        let imm := (w ▷ 32).toUInt32
        if regs ≥ 0xb0 then ⟨text, lead, barr, pc, fl, false⟩
        else if regs &&& 15 ≥ 10 then
          if regs &&& 15 == 10 && (kind == 6 || (w.toUInt8 == 0x07 && ver.manualStackFrameBump && imm &&& 63 == 0)) then
            mark ver ready reg funcs tags hg n hn (pc + 1) fl text lead barr ht
          else ⟨text, lead, barr, pc, fl, false⟩
        else if kind == 8 then
          if pc + 1 < n then
            if byteAt text ((pc + 1) ◁ 3) == 0 then mark ver ready reg funcs tags hg n hn (pc + 2) fl text lead barr ht else ⟨text, lead, barr, pc, fl, false⟩
          else ⟨text, lead, barr, pc, fl, false⟩
        else if kind == 11 then mark ver ready reg funcs tags hg n hn (pc + 1) fl text (if pc + 1 < n then orBit lead (pc + 1) else lead) barr ht
        else if kind == 2 then
          if (if ver.callxUsesDst then true else if ver.callxUsesSrc then regs < 0xa0 else imm < 10) then
            mark ver ready reg funcs tags hg n hn (pc + 1) (fl ||| 5) text (if pc + 1 < n then orBit lead (pc + 1) else lead) (if pc + 1 < n then orBit barr (pc + 1) else barr) ht
          else ⟨text, lead, barr, pc, fl, false⟩
        else if (kind == 9 && imm < 32) || (kind == 10 && imm < 64) || (kind == 3 && imm != 0) ||
            (kind == 4 && (imm == 16 || imm == 32 || imm == 64)) then mark ver ready reg funcs tags hg n hn (pc + 1) fl text lead barr ht
        else ⟨text, lead, barr, pc, fl, false⟩
  else ⟨text, lead, barr, n, fl, true⟩
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact step_lt h (by omega) (by decide) (by decide)

/-- Starts a new block where one has run for `DirectEntries.maxBlock` slots, as `DirectEntries.splitLong` does. `len` counts the slots since the last start.
A slot whose opcode is zero is the second half of an `lddw`. -/
def cut (text : ByteArray) (n pc len : UInt32) (lead : ByteArray) : ByteArray :=
  if h : pc < n then
    if bitAt lead pc then cut text n (pc + 1) 1 lead
    else if len ≥ 1023 && opcOr text pc != 0 then cut text n (pc + 1) 1 (orBit lead pc)
    else cut text n (pc + 1) (len + 1) lead
  else lead
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact next_lt h

open_private Trjitt.Ir.DirectEntries.shortWords from Trjitt.Ir.DirectEntries

/-- The starts of blocks once long blocks are split. Most programs show by the words of the set alone that no block is long. -/
@[noinline] def starts (text lead : ByteArray) (size : Nat) (n : UInt32) : ByteArray := if shortWords lead (size / 64) 0 0 then lead else cut text n 0 0 lead

/-! ## A word for each opcode -/

/-- What the second walk does with a slot. -/
inductive Kind where
  | load | store | storeImm | plain | plainImm | branch | branchImm | leave | copy | addImm | subImm | shl | shr | call | wide | callx | endian
  deriving DecidableEq

/-- Four bytes for an opcode: what to do, the bytes of an access, tag and second byte of the slot. `i`: it has a constant. -/
@[inline] def entry (tag sub : UInt8) (_d _s _o i : Bool) (k : Kind) : UInt32 :=
  (match k, i with | .plain, true => Kind.plainImm | .branch, true => .branchImm | k, _ => k).ctorIdx.toUInt32 |||
    (((1 : UInt32) ◁ (sub &&& 3).toUInt32) ◁ 8) ||| (tag.toUInt32 ◁ 16) ||| (sub.toUInt32 ◁ 24)

def aluImm (tag sub : UInt8) (k : Kind := .plain) := entry tag sub true false false true k
def aluReg (tag sub : UInt8) (k : Kind := .plain) := entry tag sub true true false false k
def ldx (w : UInt8) := entry 7 w true true true false .load
def stx (w : UInt8) := entry 8 w true true true false .store
def sti (w : UInt8) := entry 9 w true false true true .storeImm
def jImm (tag c : UInt8) := entry tag c true false true true .branch
def jReg (tag c : UInt8) := entry tag c true true true false .branch

def entryOf (ver : Version) (opc : UInt8) : UInt32 :=
  let mv := ver.moveMemClasses
  match opc with
  | 0x07 => aluImm 1 0 .addImm | 0x17 => aluImm 1 1 (if ver.swapSubImm then .plain else .subImm)
  | 0x47 => aluImm 1 4 | 0x57 => aluImm 1 5 | 0x67 => aluImm 1 6 .shl | 0x77 => aluImm 1 7 .shr | 0xa7 => aluImm 1 10 | 0xb7 => aluImm 1 11 | 0xc7 => aluImm 1 12
  | 0xf7 => if ver.disableLddw then aluImm 1 17 else 0
  | 0x27 => if mv then sti 0 else aluImm 1 2 | 0x37 => if mv then sti 1 else aluImm 1 3
  | 0x87 => if mv then sti 2 else entry 1 8 true false false false .plain | 0x97 => if mv then sti 3 else aluImm 1 9
  | 0x04 => aluImm 3 0 | 0x14 => aluImm 3 1 | 0x24 => aluImm 3 2 | 0x34 => aluImm 3 3 | 0x44 => aluImm 3 4 | 0x54 => aluImm 3 5 | 0x64 => aluImm 3 6
  | 0x74 => aluImm 3 7 | 0x84 => entry 3 8 true false false false .plain | 0x94 => aluImm 3 9 | 0xa4 => aluImm 3 10 | 0xb4 => aluImm 3 11 | 0xc4 => aluImm 3 12
  | 0x0f => aluReg 2 0 | 0x1f => aluReg 2 1 | 0x4f => aluReg 2 4 | 0x5f => aluReg 2 5 | 0x6f => aluReg 2 6 | 0x7f => aluReg 2 7 | 0xaf => aluReg 2 10
  | 0xbf => aluReg 2 11 .copy | 0xcf => aluReg 2 12
  | 0x2f => if mv then stx 0 else aluReg 2 2 | 0x3f => if mv then stx 1 else aluReg 2 3 | 0x8f => stx 2 | 0x9f => if mv then stx 3 else aluReg 2 9
  | 0x0c => aluReg 4 0 | 0x1c => aluReg 4 1 | 0x4c => aluReg 4 4 | 0x5c => aluReg 4 5 | 0x6c => aluReg 4 6 | 0x7c => aluReg 4 7 | 0xac => aluReg 4 10
  | 0xbc => aluReg 4 11 | 0xcc => aluReg 4 12
  | 0x2c => if mv then ldx 0 else aluReg 4 2 | 0x3c => if mv then ldx 1 else aluReg 4 3 | 0x8c => ldx 2 | 0x9c => if mv then ldx 3 else aluReg 4 9
  | 0x71 => ldx 0 | 0x69 => ldx 1 | 0x61 => ldx 2 | 0x79 => ldx 3
  | 0x73 => stx 0 | 0x6b => stx 1 | 0x63 => stx 2 | 0x7b => stx 3
  | 0x72 => sti 0 | 0x6a => sti 1 | 0x62 => sti 2 | 0x7a => sti 3
  | 0x05 => entry 10 0 false false true false .leave | 0x95 => entry 18 0 false false false false .leave
  | 0x15 => jImm 11 0 | 0x25 => jImm 11 1 | 0x35 => jImm 11 2 | 0x45 => jImm 11 3 | 0x55 => jImm 11 4 | 0x65 => jImm 11 5 | 0x75 => jImm 11 6
  | 0xa5 => jImm 11 7 | 0xb5 => jImm 11 8 | 0xc5 => jImm 11 9 | 0xd5 => jImm 11 10
  | 0x1d => jReg 12 0 | 0x2d => jReg 12 1 | 0x3d => jReg 12 2 | 0x4d => jReg 12 3 | 0x5d => jReg 12 4 | 0x6d => jReg 12 5 | 0x7d => jReg 12 6
  | 0xad => jReg 12 7 | 0xbd => jReg 12 8 | 0xcd => jReg 12 9 | 0xdd => jReg 12 10
  | 0x16 => jImm 13 0 | 0x26 => jImm 13 1 | 0x36 => if ver.enablePqr then aluImm 1 15 else jImm 13 2 | 0x46 => if ver.enablePqr then aluImm 3 3 else jImm 13 3
  | 0x56 => if ver.enablePqr then aluImm 1 3 else jImm 13 4 | 0x66 => if ver.enablePqr then aluImm 3 9 else jImm 13 5
  | 0x76 => if ver.enablePqr then aluImm 1 9 else jImm 13 6 | 0x86 => aluImm 3 2 | 0x96 => aluImm 1 2
  | 0xa6 => jImm 13 7 | 0xb6 => if ver.enablePqr then aluImm 1 16 else jImm 13 8 | 0xc6 => if ver.enablePqr then aluImm 3 13 else jImm 13 9
  | 0xd6 => if ver.enablePqr then aluImm 1 13 else jImm 13 10 | 0xe6 => aluImm 3 14 | 0xf6 => aluImm 1 14
  | 0x1e => jReg 14 0 | 0x2e => jReg 14 1 | 0x3e => if ver.enablePqr then aluReg 2 15 else jReg 14 2 | 0x4e => if ver.enablePqr then aluReg 4 3 else jReg 14 3
  | 0x5e => if ver.enablePqr then aluReg 2 3 else jReg 14 4 | 0x6e => if ver.enablePqr then aluReg 4 9 else jReg 14 5
  | 0x7e => if ver.enablePqr then aluReg 2 9 else jReg 14 6 | 0x8e => aluReg 4 2 | 0x9e => aluReg 2 2
  | 0xae => jReg 14 7 | 0xbe => if ver.enablePqr then aluReg 2 16 else jReg 14 8 | 0xce => if ver.enablePqr then aluReg 4 13 else jReg 14 9
  | 0xde => if ver.enablePqr then aluReg 2 13 else jReg 14 10 | 0xee => aluReg 4 14 | 0xfe => aluReg 2 14
  | 0x85 => entry 0 0 false false false false .call | 0x18 => entry 6 0 true false false false .wide
  | 0x8d => entry 17 0 false false false false .callx | 0xd4 => entry 5 0 true false false false .endian | 0xdc => entry 5 3 true false false false .endian
  | _ => 0

def tableOf (ver : Version) : ByteArray := (List.range 256).foldl (fun t k => baWriteU32LE t (4 * k) (entryOf ver k.toUInt8)) (zeroByteArray 1024)
def tables : Array ByteArray := #[tableOf .v0, tableOf .v1, tableOf .v2, tableOf .v3]
def table (ver : Version) : ByteArray := tables[ver.ctorIdx]!

/-! ## Windows: the notebook of a group

Bytes: 0 the distance from `r10` of each register that is a copy (four bytes each), 40 the open run of each register, 88 the number of accesses and of
runs, and from 96 on records of 32 bytes. Record `i` holds run `i` (least offset, greatest end; last slot, accesses; window) and access `i`
(slot, run). -/

@[inline] def pair (lo hi : UInt32) : UInt64 := lo.toUInt64 ||| (hi.toUInt64 ◁ 32)
@[noinline] def grow (t : ByteArray) : ByteArray := if t.size == 0 then zeroByteArray (t.size + 96 + 32 * 64) else t ++ zeroByteArray t.size

@[inline] def slotByte (slots : ByteArray) (pc k : UInt32) {n : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27) (hs : 16 * n.toNat ≤ slots.size) (hk : k.toNat < 16) : UInt8 :=
  slots.uget ((pc ◁ 4) + k).toUSize (by have := slot_at (k := k) h hn hs (by omega); omega)

/-- Finds the runs of the group from slot `pc` to `stop`: accesses by one base that keeps its value, within 256 bytes. Offsets count from `-2^15`. `live` has a
bit for each base whose run is open, `cp` is where the next access is noted; its last value is left at 92. -/
def gather (slots : ByteArray) (win10 : Bool) (stop : UInt32) (hn : stop.toNat < 2 ^ 27) (hs : 16 * stop.toNat ≤ slots.size) (pc live cp : UInt32) (t : ByteArray) :
    ByteArray :=
  if h : pc < stop then
    let tag := slotByte slots pc 0 h hn hs (by decide)
    if tag - 7 < 3 then
      let d := slotByte slots pc 2 h hn hs (by decide)
      let base := if tag == 7 then slotByte slots pc 3 h hn hs (by decide) else d
      let gone : UInt32 := if tag == 7 then (1 : UInt32) ◁ d.toUInt32 else 0
      if base < 10 || win10 then
        let lo := (rd2 slots ((pc ◁ 4) + 4).toUSize (by have := slot_at (k := 4) h hn hs (by decide); have : (4 : UInt32).toNat = 4 := rfl; omega) ^^^ 0x8000).toUInt32
        let hi := lo + ((1 : UInt32) ◁ (slotByte slots pc 1 h hn hs (by decide)).toUInt32)
        let t := if (cp + 8).toNat ≤ t.size then t else grow t
        let r := r32 t (40 + (base.toUInt32 ◁ 2))
        let e := if (live ▷ base.toUInt32) &&& 1 != 0 then r64 t r else 0xFFFFFFFF
        let lo0 := e.toUInt32
        let hi0 := (e ▷ 32).toUInt32
        let lo1 := if lo < lo0 then lo else lo0
        let hi1 := if hi > hi0 then hi else hi0
        if lo0 != 0xFFFFFFFF && hi1 - lo1 ≤ 256 then
          let seen := r64 t (r + 8)
          let t := if lo1 == lo0 && hi1 == hi0 then t else w64 t r (pair lo1 hi1)
          gather slots win10 stop hn hs (pc + 1) (live &&& ~~~gone) (cp + 32) (w64 (w64 t (r + 8) (((seen ▷ 32) + 1) ◁ 32 ||| pc.toUInt64)) cp (pair pc r))
        else
          let used := r32 t 88
          let r := 96 + used
          let t := w64 t r (pair lo hi)
          let t := w64 t (r + 8) (pair pc 1)
          let t := w32 t (r + 16) pc
          let t := w32 t (40 + (base.toUInt32 ◁ 2)) r
          let t := w32 t 88 (used + 32)
          gather slots win10 stop hn hs (pc + 1) ((live ||| ((1 : UInt32) ◁ base.toUInt32)) &&& ~~~gone) (cp + 32) (w64 t cp (pair pc r))
      else gather slots win10 stop hn hs (pc + 1) (live &&& ~~~gone) cp t
    else if tag - 1 < 6 || tag == 21 then gather slots win10 stop hn hs (pc + 1) (live &&& ~~~((1 : UInt32) ◁ (slotByte slots pc 2 h hn hs (by decide)).toUInt32)) cp t
    else if tag == 10 || tag - 15 < 4 then gather slots win10 stop hn hs (pc + 1) 0 cp t
    else if tag == 20 then gather slots win10 stop hn hs (pc + 1) (live &&& 0x3FF) cp t
    else if tag == 29 then gather slots win10 stop hn hs (pc + 1) (live &&& ~~~((1 : UInt32) ◁ (slotByte slots pc 4 h hn hs (by decide)).toUInt32)) cp t
    else gather slots win10 stop hn hs (pc + 1) live cp t
  else w32 t 92 cp
termination_by stop.toNat - pc.toNat
decreasing_by all_goals exact next_lt h

/-- Gives every run a window, as `FusedPipeline.assignWindows` does, and writes over its bounds what its accesses add to their first word: tag, window and
minus the least offset. -/
def assign (stop : UInt32) (hs : stop.toNat ≤ 2 ^ 31) (r r0 r1 : UInt32) (t : ByteArray) : ByteArray :=
  if h : r < stop then
    let first := r32 t (r + 16)
    let zero := r0 == 0xFFFFFFFF || r32 t (r0 + 8) < first ||
      (!(r1 == 0xFFFFFFFF || r32 t (r1 + 8) < first) &&
        (let c0 := r32 t (r0 + 12)
         let c1 := r32 t (r1 + 12)
         c0 < c1 || (c0 == c1 && r0 ≤ r1)))
    let least := (r64 t r ◁ 48) ^^^ 0x8000000000000000
    if zero then assign stop hs (r + 32) r r1 (w64 t r (18 - least))
    else assign stop hs (r + 32) r0 r (w64 t r (274 - least))
  else t
termination_by stop.toNat - r.toNat
decreasing_by all_goals exact step_lt h hs (by decide) (by decide)

/-- The accesses from the record `at` on go through the windows of their runs. -/
@[noinline] def rewrite (t : ByteArray) (stop : UInt32) (hs : stop.toNat ≤ 2 ^ 31) (at' : UInt32) (slots : ByteArray) : ByteArray :=
  if h : at' < stop then
    let c := r64 t at'
    let pos := c.toUInt32 ◁ 4
    let s := r64 slots pos
    rewrite t stop hs (at' + 32) (w64 slots pos (s + (s &&& 0xFF00) + ((s ◁ 16) &&& 0xFFFF000000000000) + r64 t (c ▷ 32).toUInt32))
  else slots
termination_by stop.toNat - at'.toNat
decreasing_by exact step_lt h hs (by decide) (by decide)

/-! ## The second `m` holds the registers that are copies of `r10` (bits 0 to 9) and the slot up to which a macro reaches (32 on). `lw` is the word of 64 leader bits in which
`pc` lies. `g` is the first access of the group that may use a window, or `n`. `cf` is what does not change: the size of a frame (0 to 15, 0 if the program moves
frames by hand), whether accesses through `r10` may use a window (16), whether a program has indirect calls (17), and the version (24 on). -/

@[inline] def kill (m d : UInt64) : UInt64 := m &&& ~~~((1 : UInt64) ◁ d)
@[inline] def bit (m : UInt64) (d : UInt64) : Bool := (m ▷ d) &&& 1 != 0
@[inline] def verOf (cf : UInt64) : UInt64 := cf ▷ 24

@[inline] def tagOf (slots : ByteArray) (pc k : UInt32) : UInt8 := byteAt slots ((pc ◁ 4) + k)

/-- An offset as a number of 32 bits. -/
@[inline] def signed (off : UInt16) : UInt32 := (Int16.ofUInt16 off).toInt32.toUInt32

/-- The base of the load at `pc` once copies of `r10` are folded: 10 where the access goes to `r10` itself. -/
@[inline] def baseOf (t text : ByteArray) (m : UInt64) (pc : UInt32) : UInt8 :=
  let b := regsOr text pc ▷ 4
  if b < 10 && bit m b.toUInt64 then
    if r32 t (b.toUInt32 ◁ 2) + signed (offOr text pc) + 0x8000 < 0x10000 then 10 else b
  else b

@[inline] def ends (k : UInt8) : Bool := k - 5 < 2 || k == 7

/-- `FusedPipeline.quickLoadContinuation` at the leader `pc`: what lies before is in the slots, what comes is in the text. -/
@[noinline] def goesOn (text tab : ByteArray) (hb : tab.size = 1024) (lead barr t slots : ByteArray) (n pc : UInt32) (m : UInt64) : Bool :=
  if pc < 2 || pc + 2 > n then false else
  if kindOf tab hb (opcOr text pc) != 0 then false else
  let branch := tagOf slots (pc - 1) 0
  if branch < 11 || branch > 14 || tagOf slots (pc - 2) 0 != 7 then false else
  let a := tagOf slots (pc - 2) 3
  let b := baseOf t text m pc
  if a ≥ 10 || b ≥ 10 then false else
  let d2 := regsOr text pc &&& 15
  let d1 := tagOf slots (pc - 2) 2
  let ends1 := (let o := opcOr text (pc + 1); (ends (kindOf tab hb o) && o != 0x05))
  if bitAt lead (pc - 2) then a == b && d1 != a && d2 != a && ends1
  else if pc < 3 || pc + 3 > n || !bitAt lead (pc - 3) || tagOf slots (pc - 3) 0 != 7 || kindOf tab hb (opcOr text (pc + 1)) != 0 ||
      !(let o := opcOr text (pc + 2); ends (kindOf tab hb o) && o != 0x05) then false else
  let c := tagOf slots (pc - 3) 3
  let d := baseOf t text (if bitAt barr (pc + 1) then 0 else kill m d2.toUInt64) (pc + 1)
  if c ≥ 10 || c == a || !((c == b && a == d) || (a == b && c == d)) then false else
  let d0 := tagOf slots (pc - 3) 2
  let d3 := regsOr text (pc + 1) &&& 15
  d0 != a && d0 != c && d1 != a && d1 != c && d2 != a && d2 != c && d3 != a && d3 != c

/-- The word of 64 leader bits that holds bit `pc`. The last bytes of the set may be fewer than eight. -/
@[noinline] def leadWord (lead : ByteArray) (pc : UInt32) : UInt64 :=
  let i := (pc ▷ 6) ◁ 3
  if (i + 8).toNat ≤ lead.size then r64 lead i else tail lead i 0 0 8
where
  tail (lead : ByteArray) (i : UInt32) (k acc : UInt64) : Nat → UInt64
    | 0 => acc
    | f + 1 => tail lead i (k + 1) (acc ||| ((if h : (i + k.toUInt32).toNat < lead.size then lead[(i + k.toUInt32).toNat] else 0).toUInt64 ◁ (k ◁ 3))) f

@[inline] def zextWidth (u : UInt32) : UInt32 := if u == 56 then 8 else if u == 48 then 16 else if u == 32 then 32 else 0

/-- Width of the mask `2^w - 1`, for `w` from 1 to 30, else 0. -/
@[inline] def maskWidth (m : UInt32) : UInt32 := if m == 0 || m ≥ 0x40000000 || (m &&& (m + 1)) != 0 then 0 else (m + 1).toUInt64.log2.toUInt32

/-- The macro that begins at `pc`, whose word is `w` and whose next word `v` names the same destination: the slot's first word, or 0. -/
@[noinline] def macroLo (text lead : ByteArray) (n pc : UInt32) (w v : UInt64) : UInt64 :=
  let d := (w ▷ 8) &&& 15
  let s := (w ▷ 12) &&& 15
  let shift := fun (a b : UInt64) (k3 : UInt64) =>
    -- `a` shifts left, `b` shifts back
    if (a ▷ 32) == (b ▷ 32) && zextWidth (a ▷ 32).toUInt32 != 0 then
      if b.toUInt8 == 0x77 then k3 ||| (7 ◁ 8) else if b.toUInt8 == 0xc7 then k3 ||| (8 ◁ 8) else 0
    else 0
  let field := fun (a b : UInt64) (k3 : UInt64) =>
    let lsb := (a ▷ 32).toUInt32
    let wd := maskWidth (b ▷ 32).toUInt32
    if b.toUInt8 == 0x57 && lsb - 1 < 63 && wd != 0 && lsb + wd ≤ 64 then k3 ||| (9 ◁ 8) else 0
  if w.toUInt8 == 0xbf then
    if v.toUInt8 == 0x07 then if d != s then 0x22020B1D ||| (d ◁ 32) ||| (s ◁ 40) else 0
    else if s < 10 && pc + 3 ≤ n && (v.toUInt8 == 0x67 || v.toUInt8 == 0x77) then
      let u := wordAt text (pc + 2)
      if (u ▷ 8) &&& 15 == d && !bitAt lead (pc + 2) then
        let k3 := (0x3303001D : UInt64) ||| (d ◁ 32) ||| (s ◁ 40)
        if v.toUInt8 == 0x67 then shift v u k3 else field v u k3
      else 0
    else 0
  else
    let k2 := (0x2202001D : UInt64) ||| (d ◁ 32) ||| (d ◁ 40)
    if w.toUInt8 == 0x67 then shift w v k2 else field w v k2

/-- The second word of the macro `lo` at `pc`. -/
@[noinline] def macroHi (text : ByteArray) (pc : UInt32) (lo : UInt64) : UInt64 :=
  let k := (lo ▷ 8).toUInt8
  let last := pc + ((lo ▷ 16).toUInt8.toUInt32 - 1)
  if k == 11 then wordAt text last ▷ 32
  else if k == 9 then (wordAt text (last - 1) ▷ 32) ||| ((maskWidth (wordAt text last ▷ 32).toUInt32).toUInt64 ◁ 32)
  else (zextWidth (wordAt text last ▷ 32).toUInt32).toUInt64

@[inline] def out (slots : ByteArray) (pc : UInt32) (lo : UInt64) : ByteArray := w64 slots (pc ◁ 4) lo
@[inline] def out2 (slots : ByteArray) (pc : UInt32) (lo hi : UInt64) : ByteArray := w64 (w64 slots (pc ◁ 4) lo) ((pc ◁ 4) + 8) hi

/-- A copy of `r10` moves by the constant `c`: its new distance, or `2^31` where that is more than 2^16. -/
@[noinline] def moved (t : ByteArray) (d : UInt32) (down : Bool) (c : UInt32) : UInt32 :=
  let a := (r32 t (d ◁ 2)).toInt32.toInt64.toUInt64
  let c := c.toInt32.toInt64.toUInt64
  let x := (if down then a - c else a + c) + 0x10000
  if x ≤ 0x20000 then x.toUInt32 - 0x10000 else 0x80000000

/-- The windows of the group whose accesses begin at `g` and which ends in front of `pc`. Most groups have one run, which takes window 0. -/
@[noinline] def windows (slots : ByteArray) (win10 : Bool) (g pc : UInt32) (t : ByteArray) : ByteArray :=
  if h : pc.toNat < 2 ^ 27 ∧ 16 * pc.toNat ≤ slots.size then
    let t := gather slots win10 pc h.1 h.2 g 0 120 (w32 t 88 0)
    let used := r32 t 88
    if used == 32 then w64 t 96 (18 - ((r64 t 96 ◁ 48) ^^^ 0x8000000000000000))
    else if hs : (96 + used).toNat ≤ 2 ^ 31 then assign (96 + used) hs 96 0xFFFFFFFF 0xFFFFFFFF t else t
  else t
@[noinline] def flush (t slots : ByteArray) : ByteArray :=
  let stop := r32 t 92
  if hs : stop.toNat ≤ 2 ^ 31 then rewrite t stop hs 120 slots else slots

@[inline] def offIn (off : UInt16) : UInt64 := off.toUInt64 ◁ 32
@[inline] def dstIn (d : UInt8) : UInt64 := d.toUInt64 ◁ 16
@[inline] def srcIn (s : UInt8) : UInt64 := s.toUInt64 ◁ 24
@[inline] def outHi (slots : ByteArray) (pc imm : UInt32) : ByteArray := w64 slots ((pc ◁ 4) + 8) imm.toUInt64
@[inline] def copies (m : UInt64) (d : UInt8) : UInt64 := m ||| ((1 : UInt64) ◁ d.toUInt64)
/-- `width` bytes at the offset `x` lie in the frame below `r10`. -/
@[inline] def framed (cf : UInt64) (x width : UInt32) : Bool :=
  let size := cf.toUInt32 &&& 0xFFFF
  x + size < size && x + size + width ≤ size

/-- The slot of an access by way of a copy of `r10`, `o` its other register. Bit 48: it may use a window. -/
@[noinline] def throughCopy (tab : ByteArray) (hb : tab.size = 1024) (t : ByteArray) (cf : UInt64) (opc kind b o : UInt8) (off : UInt16) : UInt64 :=
  let x := r32 t (b.toUInt32 ◁ 2) + signed off
  let other := if kind == 0 then dstIn o else srcIn o
  if x + 0x8000 < 0x10000 then
    if framed cf x (widthOf tab hb opc) then (headOf tab hb opc + 14) ||| dstIn o ||| offIn x.toUInt16
    else (headOf tab hb opc) ||| other ||| (if kind == 0 then srcIn 10 else dstIn 10) ||| offIn x.toUInt16 ||| ((cf &&& 0x10000) ◁ 32)
  else (headOf tab hb opc) ||| other ||| (if kind == 0 then srcIn b else dstIn b) ||| offIn off ||| 0x1000000000000

def lower (text tab : ByteArray) (hb : tab.size = 1024) (lead barr : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 27) (ht : text.size = 8 * n.toNat) (cf : UInt64) (pc : UInt32)
    (m lw : UInt64) (g : UInt32) (t slots : ByteArray) : ByteArray :=
  if h : pc < n then
    have here : In text n pc := ⟨h, hn, ht⟩
    let lw := if pc &&& 63 == 0 then leadWord lead pc else lw
    let isLead := bit lw pc.toUInt64
    if hg : (isLead && g != n && !goesOn text tab hb lead barr t slots n pc (if bitAt barr pc then 0 else m)) = true then
      let t := windows slots (cf &&& 0x10000 != 0) g pc t
      lower text tab hb lead barr n hn ht cf pc m lw n t (flush t slots)
    else
    let m := if isLead && bitAt barr pc then 0 else m
    let opc := opcAt text pc here
    let regs := regsAt text pc here
    let kind := kindOf tab hb opc
    let d := regs &&& 15
    let s := regs ▷ 4
    if kind < 3 then
      let off := offAt text pc here
      let b := if kind == 0 then s else d
      let after := if kind == 0 then kill m d.toUInt64 else m
      let slots := if kind == 2 then outHi slots pc (immAt text pc here) else slots
      if bit m b.toUInt64 then
        let lo := throughCopy tab hb t cf opc kind b (if kind == 0 then d else if kind == 1 then s else 0) off
        lower text tab hb lead barr n hn ht cf (pc + 1) after lw (if lo ▷ 48 != 0 && g == n then pc else g) t (out slots pc (lo &&& 0xFFFFFFFFFFFF))
      else if b == 10 && framed cf (signed off) (widthOf tab hb opc) then
        lower text tab hb lead barr n hn ht cf (pc + 1) after lw g t
          (out slots pc ((headOf tab hb opc + 14) ||| dstIn (if kind == 0 then d else if kind == 1 then s else 0) ||| offIn off))
      else
        lower text tab hb lead barr n hn ht cf (pc + 1) after lw (if g == n && (b < 10 || cf &&& 0x10000 != 0) then pc else g) t
          (out slots pc (headOf tab hb opc ||| dstIn d ||| srcIn (if kind == 2 then 0 else s) ||| offIn off))
    else if kind == 3 then
      lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t (out slots pc (headOf tab hb opc ||| dstIn d ||| srcIn (if opc &&& 0xF7 == 0x84 || opc == 0x87 then 0 else s)))
    else if kind == 4 then
      lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t (outHi (out slots pc (headOf tab hb opc ||| dstIn d)) pc (immAt text pc here))
    else if kind == 5 then lower text tab hb lead barr n hn ht cf (pc + 1) m lw g t (out slots pc (headOf tab hb opc ||| dstIn d ||| srcIn s ||| offIn (offAt text pc here)))
    else if kind == 6 then
      lower text tab hb lead barr n hn ht cf (pc + 1) m lw g t (outHi (out slots pc (headOf tab hb opc ||| dstIn d ||| offIn (offAt text pc here))) pc (immAt text pc here))
    else if kind == 7 then lower text tab hb lead barr n hn ht cf (pc + 1) 0 lw g t (out slots pc (headOf tab hb opc ||| (if opc == 0x05 then offIn (offAt text pc here) else 0)))
    else if kind == 8 then
      let mac := if pc + 1 < n && opcOr text (pc + 1) &&& 0x8F == 7 && regsOr text (pc + 1) &&& 15 == d && !bitAt lead (pc + 1) then
        macroLo text lead n pc (wordAt text pc) (wordAt text (pc + 1)) else 0
      let slots := if mac == 0 then out slots pc (headOf tab hb opc ||| dstIn d ||| srcIn s) else out2 slots pc mac (macroHi text pc mac)
      let m := if mac == 0 then m else (m &&& 0xFFFFFFFF) ||| ((pc.toUInt64 + ((mac ▷ 16) &&& 15)) ◁ 32)
      if s == 10 then lower text tab hb lead barr n hn ht cf (pc + 1) (copies m d) lw g (w32 t (d.toUInt32 ◁ 2) 0) slots
      else if bit m s.toUInt64 then lower text tab hb lead barr n hn ht cf (pc + 1) (copies m d) lw g (w32 t (d.toUInt32 ◁ 2) (r32 t (s.toUInt32 ◁ 2))) slots
      else lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t slots
    else if kind == 9 || kind == 10 then
      if d == 10 then lower text tab hb lead barr n hn ht cf (pc + 1) 0 lw g t (outHi (out slots pc 20) pc (immAt text pc here))
      else
        let slots := outHi (out slots pc (headOf tab hb opc ||| dstIn d)) pc (immAt text pc here)
        if bit m d.toUInt64 then
          let x := moved t d.toUInt32 (kind == 10) (immAt text pc here)
          if x == 0x80000000 then lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t slots
          else lower text tab hb lead barr n hn ht cf (pc + 1) m lw g (w32 t (d.toUInt32 ◁ 2) x) slots
        else lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t slots
    else if kind == 11 || kind == 12 then
      let mac := if pc + 1 < n && regsOr text (pc + 1) &&& 15 == d && !bitAt lead (pc + 1) && (m ▷ 32).toUInt32 ≤ pc then
        macroLo text lead n pc (wordAt text pc) (wordAt text (pc + 1)) else 0
      if mac == 0 then lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t (outHi (out slots pc (headOf tab hb opc ||| dstIn d)) pc (immAt text pc here))
      else lower text tab hb lead barr n hn ht cf (pc + 1) ((kill m d.toUInt64 &&& 0xFFFFFFFF) ||| ((pc + 2).toUInt64 ◁ 32)) lw g t (out2 slots pc mac (macroHi text pc mac))
    else if kind == 13 then
      if s == 1 || (s != 0 && verOf cf == 3) then
        let dest := pc + 1 + immAt text pc here
        lower text tab hb lead barr n hn ht cf (pc + 1) (if cf &&& 0x20000 != 0 then 0 else m &&& 0x3C0) lw g t (outHi (out slots pc 15) pc (if s == 1 && dest < n then dest else n))
      else lower text tab hb lead barr n hn ht cf (pc + 1) 0 lw g t (outHi (out slots pc 16) pc (immAt text pc here))
    else if kind == 14 then
      lower text tab hb lead barr n hn ht cf (pc + 2) (kill m d.toUInt64) (if (pc + 2) &&& 63 == 1 then leadWord lead (pc + 2) else lw) g t
        (out2 slots pc (6 ||| dstIn d) (pair (immAt text pc here) (wordAt text (pc + 1) ▷ 32).toUInt32))
    else if kind == 15 then
      let r := if verOf cf == 3 then d else if verOf cf == 2 then s else (immAt text pc here).toUInt8 &&& 15
      lower text tab hb lead barr n hn ht cf (pc + 1) 0 lw g t (out slots pc (17 ||| dstIn r))
    else
      lower text tab hb lead barr n hn ht cf (pc + 1) (kill m d.toUInt64) lw g t (out slots pc ((headOf tab hb opc ||| dstIn d) + (((immAt text pc here ▷ 5) &&& 3).toUInt64 ◁ 8)))
  else if g != n then
    let t := windows slots (cf &&& 0x10000 != 0) g n t
    flush t slots
  else slots
termination_by (n.toNat - pc.toNat, if g = n then 0 else 1)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (step_lt h (by omega) (by decide) (by decide))
    | (have : g ≠ n := by
         simp only [Bool.and_eq_true, bne_iff_ne] at hg; exact hg.1.2
       rw [ite_eq_right this]; simp only [↓reduceIte]; exact Prod.Lex.right _ (by decide))

/-! ## The front end -/

/-- The three flags as the back end reads them. -/
def summary (fl : UInt32) : CfgSummary :=
  { numBlocks := 0, blockStart := #[], blockEnd := #[], pcToBlock := ByteArray.empty, rpoOrder := #[], predCount := ByteArray.empty,
    singlePred := ByteArray.empty, liveIn := ByteArray.empty, liveOut := ByteArray.empty,
    hasInternalCalls := fl &&& 1 != 0, hasSyscalls := fl &&& 2 != 0, hasCallReg := fl &&& 4 != 0 }

/-- The passes one after the other, over a text whose calls are resolved. -/
@[noinline] def byPasses (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entryPc : Nat) : Except VerifyError (PackedIrProg × CfgSummary) := do
  let ir := OptPreset.quick.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg text entryPc)
  return (ir, FastFrontend.buildCallFlagsCfg ir)

@[noinline] def configOf (ver : Version) (cfg : AgaveConfig) (hcr : Bool) : UInt64 :=
  (if ver.manualStackFrameBump then 0 else (min cfg.stackFrameSize 32768).toUInt64) ||| (if cfg.enableStackFrameGaps then 0 else 0x10000) ||| (if hcr then 0x20000 else 0) |||
    (ver.ctorIdx.toUInt64 ◁ 24)

/-- The text with its calls resolved: by the host's two tables, or as it is where the host gives none. With none, `resolveLegacyCalls` by empty tables would be
wrong: it makes a system call of every call it does not find. -/
def callsOf (ver : Version) (calls : Option (ByteArray × ByteArray)) (text : ByteArray) : ByteArray :=
  match calls with
  | none => text
  | some (syscallKeys, funcs) => LegacyRegistry.resolveLegacyCalls ver syscallKeys funcs text

def front (ver : Version) (cfg : AgaveConfig) (calls : Option (ByteArray × ByteArray)) (text : ByteArray) (entryPc : Nat) :
    Except VerifyError (PackedIrProg × CfgSummary) :=
  let n := text.size / 8
  let m := n.toUInt32
  let tags := Trjitt.Backend.X64Lazy.classes ver
  let tab := table ver
  let ready := calls.isNone || ver.staticSyscalls
  let syscallKeys := match calls with | some (k, _) => k | none => .empty
  let funcs := match calls with | some (_, f) => f | none => .empty
  let reg := if ready then .empty else registry syscallKeys funcs
  -- An entry in the second half of an `lddw` starts a block where no instruction is. That is seen before the first walk.
  if h : (m.toNat < 2 ^ 25 ∧ text.size = 8 * m.toNat ∧ tags.size = 256 ∧ tab.size = 1024) ∧ entryPc < n ∧ syscallKeys.size < 2 ^ 26 ∧ funcs.size < 2 ^ 27 ∧
      (ready ∨ baReadU64LE reg (reg.size - 8) = 0) ∧ opcOr text entryPc.toUInt32 ≠ 0 then
    have small : m.toNat < 2 ^ 27 := by have := h.1.1; omega
    let bits := (((BitSet.empty n).set 0).set entryPc).bytes
    let bits2 := (((BitSet.empty n).set 0).set entryPc).bytes
    match mark ver ready reg funcs tags h.1.2.2.1 m small 0 0 text bits bits2 h.1.2.1 with
    | ⟨text, lead, barr, stop, fl, fine⟩ =>
      if ht : (fine = true ∧ opcOr text entryPc.toUInt32 ≠ 0) ∧ text.size = 8 * m.toNat then
        let lead := starts text lead n m
        let hcr := fl &&& 4 != 0
        let slots := lower text tab h.1.2.2.2 lead (if hcr then lead else barr) m small ht.2 (configOf ver cfg hcr) 0 0 0 m (grow .empty) (zeroByteArray (16 * n))
        .ok (⟨ver, cfg, entryPc, n, slots, ⟨n, lead⟩, text⟩, summary fl)
      else byPasses ver cfg (if ready then text else resolveRest (!ver.disableLddw) reg funcs m (by omega) stop text) entryPc
  else byPasses ver cfg (callsOf ver calls text) entryPc

end Trjitt.Ir.QuickFront
