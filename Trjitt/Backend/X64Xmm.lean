import Trjitt.Backend.WindowEdges
import Trjitt.Backend.LoopSuperblock

/-! Plan XMM live ranges on the actual slice boundaries. Only a consumer
    commits its producer's MOVQ. No state is assumed at a public PC. -/
namespace Trjitt.Backend.X64Xmm

open Trjitt.Ir Trjitt.Sbpf

structure Use where
  xmm : UInt8 := 0
  delta : Int32 := 0
  nullable : Bool := false
  deriving Inhabited

structure Frame where
  off : Int16
  xmm : UInt8
  pc : Nat
  slice : Nat
  deriving Inhabited

structure Hint where
  first : Use := {}
  second : Use := {}
  save0 : UInt8 := 0
  save1 : UInt8 := 0
  incoming : UInt16 := 0
  invalidate : UInt16 := 0
  frame : UInt8 := 0
  repair : List Frame := []
  deriving Inhabited

abbrev Plan := Array Hint

@[inline] def hint (p : Plan) (pc : Nat) : Hint :=
  if h : pc < p.size then p[pc] else {}

structure Window where
  g : WindowGuardPlan
  pc : Nat
  xmm : UInt8
  event : Nat
  deriving Inhabited

structure Event where
  pc : Nat
  publicEntry : Bool
  deriving Inhabited

structure State where
  hints : Plan
  wins : List Window := []
  events : Array Event := #[]
  cursor : UInt8 := 7

/-- Read and write tables may have different host bases. A subrange with
    a different minimum needs an adjustment *after* checking for a miss. -/
def covers (a b : WindowGuardPlan) : Bool :=
  a.baseReg == b.baseReg && a.writable == b.writable && b.span > 0 &&
  b.span ≤ a.span && a.span < 0x80000000 && a.minOff ≤ b.minOff &&
  (b.minOff.toUInt32 - a.minOff.toUInt32) ≤ a.span - b.span

/-- Each event can enter with no certificate (public label or cold replay).
    Mark precisely the slots to clear there. A bounded horizon keeps this
    walk linear even for very large generated straight-line programs. -/
def request (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) : State := Id.run do
  if g.winSlot > 1 || g.baseReg > 10 then return s
  let count := s.events.size
  if let some w := s.wins.find? (fun w =>
      w.pc != pc && count - w.event ≤ 32 && covers w.g g) then
    -- Consume the state before updating the PC array. Returning from a
    -- for-in over wins would keep another reference to the whole slab.
    let ⟨hints, wins, events, cursor⟩ := s
    let mut p := hints
    let src := p[w.pc]!
    p := p.set! w.pc (if w.g.winSlot == 0 then { src with save0 := w.xmm }
                      else { src with save1 := w.xmm })
    let mask := (1 : UInt16) <<< w.xmm.toUInt16
    for i in [w.event:events.size] do
      let e := events[i]!
      let h := p[e.pc]!
      p := p.set! e.pc (if e.publicEntry then { h with incoming := h.incoming ||| mask }
                         else { h with invalidate := h.invalidate ||| mask })
    let use : Use := ⟨w.xmm, g.minOff - w.g.minOff, w.event != events.size⟩
    let h := p[pc]!
    p := p.set! pc (if second then { h with second := use } else { h with first := use })
    return ⟨p, wins, events, cursor⟩
  let x := s.cursor
  let w : Window := ⟨g, pc, x, s.events.size⟩
  return { s with wins := w :: s.wins.filter (·.xmm != x), cursor := if x == 12 then 7 else x+1 }

def disjoint (off : Int16) (width : MemWidth) (f : Frame) : Bool :=
  let a := Int32.ofInt off.toInt
  let b := Int32.ofInt f.off.toInt
  a + Int32.ofUInt32 width.bytes.toUInt32 ≤ b || b + 8 ≤ a

/-- On a slow rejoin, the stepper has already performed any frame store.
    Recreate live mirrors from the write-through frame there. -/
def forward (p : Plan) (blk : MachBlock) (si pc : Nat) (f : Frame) : Plan := Id.run do
  let mut p := p
  p := p.set! f.pc { p[f.pc]! with frame := f.xmm }
  p := p.set! pc { p[pc]! with frame := f.xmm }
  for j in [f.slice:si] do
    let sl := blk.slices[j]!
    if sl.kind != .plain then
      let k := sl.startPc.toNat
      let h := p[k]!
      if !h.repair.any (·.xmm == f.xmm) then
        p := p.set! k { h with repair := f :: h.repair }
  return p

/-- This exact single access either faults or returns a translated pointer,
    even on the slow path. Other guards may rejoin without a pointer. -/
def singletonHeadFits (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (g : WindowGuardPlan) : Bool :=
  sl.startPc < 0x400000 &&
  blk.blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + 1) < 1024 &&
  match ir.getSlot sl.startPc.toNat with
  | .fastWinLoad ws w _ base off d | .fastWinStoreReg ws w base _ off d
  | .fastWinStoreImm ws w base off d _ =>
    ws == 0 && g.winSlot == 0 && d == 0 && w.bytes.toUInt32 == g.span &&
    g.baseReg == base && g.minOff == Int32.ofInt off.toInt
  | _ => false

def block (ir : PackedIrProg) (blk : MachBlock) (s : State) : State := Id.run do
  let mut s := s
  let mut frames : List Frame := []
  let mut fx : UInt8 := 13
  -- An implicit plain slice still scans definitions, calls and frame
  -- traffic, just like an explicit singleton. No guard repair can be
  -- needed inside it, so forward's cross-slice range is always empty.
  for si in [:max 1 blk.slices.size] do
    let sl : MachSlice := if blk.slices.isEmpty then
        ⟨blk.startPc, blk.endPc, 0, blk.blockMaxCu, .plain⟩
      else blk.slices[si]!
    let start := sl.startPc.toNat
    let mut replay := false
    match sl.kind with
    | .plain => pure ()
    | .guarded1 g =>
      -- A singleton store can call out for COW. Do not carry older
      -- certificates through it (even when it has a plain suffix).
      s := request s start g false
      if g.writable && s.hints[start]!.first.xmm == 0 then
        s := { s with wins := s.wins.filter (·.pc == start) }
      let use := s.hints[start]!.first
      replay := if use.xmm != 0 then use.nullable
                else sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g
    | .guarded2 a b =>
      s := request (request s start a false) start b true
      replay := true
    if replay then s := { s with events := s.events.push ⟨start, false⟩ }
    let mut defs : UInt16 := 0
    let mut pc := start
    for _ in [start:sl.endPc.toNat] do
      if pc ≥ sl.endPc.toNat then break
      let op := ir.getSlot pc
      defs := defs ||| LoopSuperblock.written op
      -- A frame mirror names the slot `r10 + off`. Any write to `r10` ends it.
      if LoopSuperblock.written op &&& IrOpView.regBit 10 != 0 then frames := []
      match op with
      | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. =>
        defs := 0xffff
        frames := []
      | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. =>
        frames := []
      | .fastFrameStoreImm w off _ => frames := frames.filter (disjoint off w)
      | .fastFrameStoreReg w src off =>
        frames := frames.filter (disjoint off w)
        if w == .b8 && src < 10 then
          frames := ⟨off, fx, pc, si⟩ :: frames.filter (·.xmm != fx)
          fx := if fx == 15 then 13 else fx+1
      | .fastFrameLoad .b8 dst off =>
        if dst < 10 then
          for f in frames do
            if f.off == off && si - f.slice ≤ 32 then
              s := { s with hints := forward s.hints blk si pc f }
      | _ => pure ()
      pc := pc + op.slotStride
    if defs != 0 then
      s := { s with wins := s.wins.filter fun w => defs &&& IrOpView.regBit w.g.baseReg == 0 }
  return s

/-- Adjacent fallthrough only. The existing private loop and widened-edge
    bodies have separate entry contracts and never participate. -/
def plan (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) : Plan := Id.run do
  let mut s : State := { hints := Array.replicate ir.numSlots {} }
  let mut prevEnd : UInt32 := 0xffffffff
  let mut current := if n > 0 then some (getBlock 0) else none
  for i in [:n] do
    let b := current.getD default
    let child := if i+1 < n then some (getBlock (i+1)) else none
    current := child
    if b.startPc >= b.endPc || edges[i]!.reuseNext || (i > 0 && edges[i-1]!.reuseNext) ||
        (LoopSuperblock.select? ir b edges[i]!.kind child).isSome then
      s := { s with wins := [] }
    else
      if prevEnd != b.startPc then s := { s with wins := [] }
      if !s.wins.isEmpty then
        s := { s with events := s.events.push ⟨b.startPc.toNat, true⟩ }
      s := block ir b s
    prevEnd := b.endPc
  return s.hints

end Trjitt.Backend.X64Xmm
