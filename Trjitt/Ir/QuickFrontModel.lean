import Trjitt.Ir.QuickFront
import Trjitt.Ir.FrameWindowScan
import Trjitt.Tactics.OpenPrivate

/-! # What the parts of the proof about `QuickFront` say to each other -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-! ## Slots and instructions by number -/

def loW (s : ByteArray) (q : Nat) : UInt64 := baReadU64LE s (16 * q)
def hiW (s : ByteArray) (q : Nat) : UInt64 := baReadU64LE s (16 * q + 8)
def opcT (T : ByteArray) (q : Nat) : UInt8 := T.get! (8 * q)
def regsT (T : ByteArray) (q : Nat) : UInt8 := T.get! (8 * q + 1)
def offT (T : ByteArray) (q : Nat) : UInt16 := baReadU16LE T (8 * q + 2)
def immT (T : ByteArray) (q : Nat) : UInt32 := baReadU32LE T (8 * q + 4)

def kindE (ver : Version) (opc : UInt8) : UInt8 := (entryOf ver opc).toUInt8
def headE (ver : Version) (opc : UInt8) : UInt64 := (entryOf ver opc ▷ 16).toUInt64

/-- The slot that the lift makes of the instruction at `q`, in the words of `lower`: no copy of `r10` known, nothing lowered, no macro. -/
def slot0 (ver : Version) (T : ByteArray) (n q : Nat) : UInt64 × UInt64 :=
  let opc := opcT T q
  let kind := kindE ver opc
  let head := headE ver opc
  let d := regsT T q &&& 15
  let s := regsT T q ▷ 4
  let off := offT T q
  let imm := immT T q
  if opc = 0 then (0, 0)
  else if kind < 2 then (head ||| dstIn d ||| srcIn s ||| offIn off, 0)
  else if kind = 2 then (head ||| dstIn d ||| srcIn 0 ||| offIn off, imm.toUInt64)
  else if kind = 3 then (head ||| dstIn d ||| srcIn (if opc &&& 0xF7 == 0x84 || opc == 0x87 then 0 else s), 0)
  else if kind = 4 then (head ||| dstIn d, imm.toUInt64)
  else if kind = 5 then (head ||| dstIn d ||| srcIn s ||| offIn off, 0)
  else if kind = 6 then (head ||| dstIn d ||| offIn off, imm.toUInt64)
  else if kind = 7 then (head ||| (if opc == 0x05 then offIn off else 0), 0)
  else if kind = 8 then (head ||| dstIn d ||| srcIn s, 0)
  else if kind < 13 then (head ||| dstIn d, imm.toUInt64)
  else if kind = 13 then
    if s == 1 || (s != 0 && ver == .v3) then
      let dest := q.toUInt32 + 1 + imm
      (15, (if s == 1 && dest < n.toUInt32 then dest else n.toUInt32).toUInt64)
    else (16, imm.toUInt64)
  else if kind = 14 then (6 ||| dstIn d, pair imm (immT T (q + 1)))
  else if kind = 15 then (17 ||| dstIn (if ver == .v3 then d else if ver == .v2 then s else imm.toUInt8 &&& 15), 0)
  else ((head ||| dstIn d) + (((imm ▷ 5) &&& 3).toUInt64 ◁ 8), 0)

/-- What the checks leave of the instruction at `q`. -/
structure Fine (ver : Version) (T : ByteArray) (n q : Nat) : Prop where
  entry : opcT T q ≠ 0 → entryOf ver (opcT T q) ≠ 0
  src   : (regsT T q ▷ 4) ≤ 10 ∨ opcT T q = 0
  dst   : (regsT T q &&& 15) < 10 ∨ opcT T q = 0 ∨
    (regsT T q &&& 15 = 10 ∧ (kindE ver (opcT T q) = 1 ∨ kindE ver (opcT T q) = 2 ∨ (opcT T q = 0x07 ∧ ver.manualStackFrameBump = true)))
  wide  : opcT T q = 0x18 → q + 1 < n ∧ opcT T (q + 1) = 0
  half  : opcT T q = 0 → 0 < q ∧ opcT T (q - 1) = 0x18

open_private Trjitt.Ir.StackAliasFold.buildBarriers from Trjitt.Ir.StackAliasFold

/-- `p` is the program of the text `T`, whose calls are resolved, and `lead`, `barr`, `fl` are what the first walk says of it. -/
structure Lifted (ver : Version) (cfg : AgaveConfig) (T : ByteArray) (n entry : Nat) (lead barr : ByteArray) (fl : UInt32) (p : PackedIrProg) : Prop where
  lifted   : FastFrontend.verifyAndLiftPacked ver cfg T entry = .ok p
  text     : T.size = 8 * n
  small    : n < 2 ^ 25
  entryLt  : entry < n
  slab     : ∃ slots, p = ⟨ver, cfg, entry, n, slots, ⟨n, lead⟩, T⟩ ∧ slots.size = 16 * n ∧ ∀ q < n, (loW slots q, hiW slots q) = slot0 ver T n q
  fine     : ∀ q < n, Fine ver T n q
  leadSize : lead.size = (BitSet.empty n).bytes.size
  /-- Main may also set the bit behind the last slot, which nothing reads. -/
  barriers : ∃ b, buildBarriers p = (⟨n, b⟩, fl &&& 4 != 0, false) ∧ b.size = barr.size ∧ ∀ q < n, (⟨n, b⟩ : BitSet).test q = (⟨n, barr⟩ : BitSet).test q
  flags    : FastFrontend.buildCallFlagsCfg p = summary fl
  first    : (⟨n, lead⟩ : BitSet).test 0 = true
  leadOp   : ∀ q < n, (⟨n, lead⟩ : BitSet).test q = true → opcT T q ≠ 0
  sub      : ∀ q < n, (⟨n, barr⟩ : BitSet).test q = true → (⟨n, lead⟩ : BitSet).test q = true

/-! ## Accesses to the frame, and windows -/

/-- The first word of a slot once accesses to the frame are lowered. The second word stays. -/
def fr (ver : Version) (cfg : AgaveConfig) (lo : UInt64) : UInt64 :=
  let tag := IrOpView.byte0 lo
  let base := if tag == 7 then IrOpView.byte3 lo else IrOpView.byte2 lo
  if tag - 7 < 3 then
    if base = 10 ∧ FusedPipeline.frameMin ver cfg ≤ FusedPipeline.fusedOff lo ∧ FusedPipeline.fusedOff lo ≤ FusedPipeline.negWidth (IrOpView.byte1 lo) then
      IrOpView.packLo (tag + 14) (IrOpView.byte1 lo) (if tag == 7 then IrOpView.byte2 lo else if tag == 8 then IrOpView.byte3 lo else 0) 0 (IrOpView.half2 lo) 0
    else lo
  else if ver.manualStackFrameBump = true ∧ tag = 1 ∧ base = 10 then 20
  else lo

/-- What the slot `lo` means for the runs of accesses: base, least offset (from `-2^15`) and end of an access that may use a window, and the registers
that keep their value. -/
def evOf (win10 : Bool) (lo : UInt64) : Option (UInt8 × UInt32 × UInt32) × UInt32 :=
  let tag := IrOpView.byte0 lo
  let d := IrOpView.byte2 lo
  if tag - 7 < 3 then
    let base := if tag == 7 then IrOpView.byte3 lo else d
    let x := (IrOpView.half2 lo ^^^ 0x8000).toUInt32
    (if base < 10 || win10 then some (base, x, x + ((1 : UInt32) ◁ (IrOpView.byte1 lo).toUInt32)) else none,
      if tag == 7 then ~~~((1 : UInt32) ◁ d.toUInt32) else 0xFFFFFFFF)
  else (none,
    if tag - 1 < 6 || tag == 21 then ~~~((1 : UInt32) ◁ d.toUInt32)
    else if tag == 10 || tag - 15 < 4 then 0
    else if tag == 20 then 0x3FF
    else if tag == 29 then ~~~((1 : UInt32) ◁ (lo ▷ 32).toUInt8.toUInt32)
    else 0xFFFFFFFF)

/-- The slot `s` through the window that `a` says, as `rewrite` writes it. -/
def winLo (s a : UInt64) : UInt64 := s + (s &&& 0xFF00) + ((s ◁ 16) &&& 0xFFFF000000000000) + a

/-- What the window code asks of a slot: small register numbers, and for an access nothing above the offset, a width code, and a second word that the
operation keeps. -/
structure WordOk (lo hi : UInt64) : Prop where
  tag  : IrOpView.byte0 lo ≤ 18
  regs : IrOpView.byte0 lo < 10 → IrOpView.byte2 lo ≤ 10 ∧ IrOpView.byte3 lo ≤ 10
  acc  : IrOpView.byte0 lo - 7 < 3 → IrOpView.byte1 lo < 4 ∧ lo ▷ 48 = 0
  bump : IrOpView.byte0 lo = 1 → IrOpView.byte2 lo = 10 → IrOpView.byte1 lo = 0
  hi   : (IrOpView.byte0 lo = 7 ∨ IrOpView.byte0 lo = 8 → hi = 0) ∧ (IrOpView.byte0 lo = 9 ∨ IrOpView.byte0 lo = 1 → hi ▷ 32 = 0)

/-! ### The runs of a group

A run is a sequence of accesses by one base that keeps its value, within 256 bytes. The group is walked from its first slot, and then its runs are given
windows from the first on. -/

structure Run where
  first : Nat
  last  : Nat
  lo    : UInt32
  hi    : UInt32
  count : Nat
  deriving Inhabited

/-- `cands` holds an access and its run; `opn b` is the run of the base `b` where the bit `b` of `live` is set. -/
structure Runs where
  runs  : Array Run := #[]
  cands : Array (Nat × Nat) := #[]
  opn   : Nat → Nat := fun _ => 0
  live  : UInt32 := 0

def Runs.isOpen (g : Runs) (b : UInt8) : Bool := (g.live ▷ b.toUInt32) &&& 1 != 0

/-- The access at `q` by `b` from `lo` to `hi`. -/
def Runs.access (g : Runs) (q : Nat) (b : UInt8) (lo hi : UInt32) : Runs :=
  let r := g.runs[g.opn b.toNat]!
  let lo1 := if lo < r.lo then lo else r.lo
  let hi1 := if hi > r.hi then hi else r.hi
  if g.isOpen b && hi1 - lo1 ≤ 256 then
    { g with runs := g.runs.set! (g.opn b.toNat) ⟨r.first, q, lo1, hi1, r.count + 1⟩, cands := g.cands.push (q, g.opn b.toNat) }
  else
    { g with runs := g.runs.push ⟨q, q, lo, hi, 1⟩, cands := g.cands.push (q, g.runs.size),
             opn := fun k => if k = b.toNat then g.runs.size else g.opn k }

/-- The slot `q`, whose first word is `lo`. -/
def Runs.step (win10 : Bool) (g : Runs) (q : Nat) (lo : UInt64) : Runs :=
  let e := evOf win10 lo
  match e.1 with
  | some (b, x, y) => { g.access q b x y with live := (g.live ||| ((1 : UInt32) ◁ b.toUInt32)) &&& e.2 }
  | none => { g with live := g.live &&& e.2 }

/-- The runs of `len` slots from `q` on, whose first words are `f`. -/
def runsFrom (win10 : Bool) (f : Nat → UInt64) : Nat → Nat → Runs → Runs
  | 0, _, g => g
  | len + 1, q, g => runsFrom win10 f len (q + 1) (g.step win10 q (f q))

/-- Whether the run `r` is over before slot `first`. -/
def Runs.over (runs : Array Run) (r : Option Nat) (first : Nat) : Bool := match r with | none => true | some r => decide (runs[r]!.last < first)

/-- The window of each run from number `i` on: `false` is window 0. `r0` and `r1` hold the windows now. -/
def windowsFrom (runs : Array Run) : Nat → Nat → Option Nat → Option Nat → List Bool
  | 0, _, _, _ => []
  | k + 1, i, r0, r1 =>
    let first := runs[i]!.first
    let c := fun r : Option Nat => runs[r.getD 0]!.count
    if Runs.over runs r0 first || (!Runs.over runs r1 first && (decide (c r0 < c r1) || (c r0 == c r1 && decide (r0.getD 0 ≤ r1.getD 0)))) then
      false :: windowsFrom runs k (i + 1) (some i) r1
    else true :: windowsFrom runs k (i + 1) r0 (some i)

/-- What the access `q` of the group from `b` to `e` adds to its first word (`winLo`): tag, window and minus the least offset of its run. -/
def winOf (win10 : Bool) (f : Nat → UInt64) (b e q : Nat) : Option UInt64 :=
  let g := runsFrom win10 f (e - b) b {}
  let w := windowsFrom g.runs g.runs.size 0 none none
  (g.cands.find? fun c => c.1 == q).map fun c =>
    (if w[c.2]! then 274 else 18) - ((g.runs[c.2]!.lo.toUInt64 ◁ 48) ^^^ 0x8000000000000000)

def isCand (win10 : Bool) (lo : UInt64) : Bool := (evOf win10 lo).1.isSome

/-- The first word of slot `q` when the group from `b` to `e`, whose words are `f`, is finished. -/
def grouped (win10 : Bool) (f : Nat → UInt64) (b e q : Nat) : UInt64 := match winOf win10 f b e q with | some a => winLo (f q) a | none => f q

end Trjitt.Ir.QuickFront
