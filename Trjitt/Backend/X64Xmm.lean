import Trjitt.Backend.WindowEdges
import Trjitt.Backend.LoopSuperblock

/-! Plan XMM live ranges on the actual slice boundaries. Only a consumer
    commits its producer's MOVQ. No state is assumed at a public PC. -/
namespace Trjitt.Backend.X64Xmm

open Trjitt.Ir Trjitt.Sbpf

structure Use where
  xmm : UInt8 := 0
  delta : Int32 := 0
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
    let use : Use := ⟨w.xmm, g.minOff - w.g.minOff⟩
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

/-- A single window operation at the head needs no spill or replay
    of independent trailing instructions. Fail closed for macros, whose
    operands can describe more than one access. -/
private def plainSuffix (ir : PackedIrProg) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 =>
    match ir.getSlot pc with
    | .nop .. | .alu64Reg .. | .alu64Imm .. | .alu32Reg .. | .alu32Imm ..
    | .endian .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. =>
      plainSuffix ir (pc+1) n
    | _ => false

def singletonHead (ir : PackedIrProg) (start stop : Nat) : Bool :=
  start+1 < stop && match ir.getSlot start with
    | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. =>
      plainSuffix ir (start+1) (stop-start-1)
    | _ => false

/-- A check that serves one access in front of a plain rest replays that access alone. The replay is not known to keep a copy of a frame
    slot, so the rest may not count on one from in front of the check. -/
def dropsFrames (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State) : Bool :=
  match sl.kind with
  | .guarded1 g => singletonHead ir sl.startPc.toNat sl.endPc.toNat &&
      !(s.hints[sl.startPc.toNat]!.first.xmm == 0 && singletonHeadFits ir blk sl g)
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
      replay := s.hints[start]!.first.xmm != 0 || (sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g)
    | .guarded2 a b =>
      s := request (request s start a false) start b true
      replay := true
    if replay then s := { s with events := s.events.push ⟨start, false⟩ }
    if dropsFrames ir blk sl s then frames := []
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

/-! ### The planner as compiled

`block` rebuilds a five-part tuple at every slot. The compiled walk keeps the parts in
arguments, which leaves one allocation per slice. -/

private abbrev Scan := State × List Frame × UInt8 × UInt16 × Nat

/-- The effect of one slot on everything but the position. -/
@[inline] private def scanSlot {α : Sort _} (blk : MachBlock) (si pc : Nat) (op : IrOpView)
    (defs : UInt16) (frames : List Frame) (fx : UInt8) (s : State)
    (next : State → List Frame → UInt8 → UInt16 → α) : α :=
  let written := LoopSuperblock.written op
  let defs := defs ||| written
  let frames := if written &&& IrOpView.regBit 10 != 0 then [] else frames
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. =>
    next s [] fx 0xffff
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => next s [] fx defs
  | .fastFrameStoreImm w off _ => next s (frames.filter (disjoint off w)) fx defs
  | .fastFrameStoreReg w src off =>
    let frames := frames.filter (disjoint off w)
    if w == .b8 && src < 10 then
      next s (⟨off, fx, pc, si⟩ :: frames.filter (·.xmm != fx)) (if fx == 15 then 13 else fx+1) defs
    else next s frames fx defs
  | .fastFrameLoad .b8 dst off =>
    if dst < 10 then
      next (frames.foldl (fun s f =>
        if f.off == off && si - f.slice ≤ 32 then
          { s with hints := forward s.hints blk si pc f } else s) s) frames fx defs
    else next s frames fx defs
  | _ => next s frames fx defs

private def scanSlots (ir : PackedIrProg) (blk : MachBlock) (si stop : Nat) :
    Nat → Nat → UInt16 → List Frame → UInt8 → State → State × List Frame × UInt8 × UInt16
  | 0, _, defs, frames, fx, s => (s, frames, fx, defs)
  | k + 1, pc, defs, frames, fx, s =>
    if pc ≥ stop then (s, frames, fx, defs) else
    let op := ir.getSlot pc
    scanSlot blk si pc op defs frames fx s fun s frames fx defs =>
      scanSlots ir blk si stop k (pc + op.slotStride) defs frames fx s

private def blockFast (ir : PackedIrProg) (blk : MachBlock) (s : State) : State := Id.run do
  let mut s := s
  let mut frames : List Frame := []
  let mut fx : UInt8 := 13
  for si in [:max 1 blk.slices.size] do
    let sl : MachSlice := if blk.slices.isEmpty then
        ⟨blk.startPc, blk.endPc, 0, blk.blockMaxCu, .plain⟩
      else blk.slices[si]!
    let start := sl.startPc.toNat
    let mut replay := false
    match sl.kind with
    | .plain => pure ()
    | .guarded1 g =>
      s := request s start g false
      if g.writable && s.hints[start]!.first.xmm == 0 then
        s := { s with wins := s.wins.filter (·.pc == start) }
      replay := s.hints[start]!.first.xmm != 0 || (sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g)
    | .guarded2 a b =>
      s := request (request s start a false) start b true
      replay := true
    if replay then s := { s with events := s.events.push ⟨start, false⟩ }
    if dropsFrames ir blk sl s then frames := []
    let (s', frames', fx', defs) :=
      scanSlots ir blk si sl.endPc.toNat (sl.endPc.toNat - start) start 0 frames fx s
    s := s'
    frames := frames'
    fx := fx'
    if defs != 0 then
      s := { s with wins := s.wins.filter fun w => defs &&& IrOpView.regBit w.g.baseReg == 0 }
  return s

private theorem scanSlots_eq (ir : PackedIrProg) (blk : MachBlock) (si stop : Nat)
    (f : Nat → Scan → Id (ForInStep Scan))
    (h : ∀ i s frames fx defs pc, f i (s, frames, fx, defs, pc) =
      if pc ≥ stop then pure (.done (s, frames, fx, defs, pc))
      else scanSlot blk si pc (ir.getSlot pc) defs frames fx s fun s frames fx defs =>
        pure (.yield (s, frames, fx, defs, pc + (ir.getSlot pc).slotStride))) :
    ∀ (l : List Nat) (s : State) (frames : List Frame) (fx : UInt8) (defs : UInt16) (pc : Nat),
      ∃ pc', (forIn l (s, frames, fx, defs, pc) f : Id Scan) =
        (let r := scanSlots ir blk si stop l.length pc defs frames fx s
         pure (r.1, r.2.1, r.2.2.1, r.2.2.2, pc'))
  | [], s, frames, fx, defs, pc => ⟨pc, rfl⟩
  | i :: l, s, frames, fx, defs, pc => by
    rw [List.forIn_cons, h, List.length_cons, scanSlots]
    by_cases hp : pc ≥ stop
    · simp only [hp, ↓reduceIte]
      exact ⟨pc, rfl⟩
    · simp only [hp, ↓reduceIte]
      have ih := scanSlots_eq ir blk si stop f h l
      unfold scanSlot
      dsimp only
      split
      all_goals first
        | exact ih _ _ _ _ _
        | (split <;> exact ih _ _ _ _ _)

private theorem forIn_foldl (blk : MachBlock) (si pc : Nat) (off : Int16) (frames : List Frame)
    (s : State) (k : State → Id (ForInStep Scan)) :
    (do let s ← forIn frames s fun f s =>
          if (f.off == off && decide (si - f.slice ≤ 32)) = true then
            pure (.yield { hints := forward s.hints blk si pc f, wins := s.wins,
                           events := s.events, cursor := s.cursor })
          else pure (.yield s)
        k s) =
      k (frames.foldl (fun s f => if f.off == off && si - f.slice ≤ 32 then
        { s with hints := forward s.hints blk si pc f } else s) s) := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    rw [List.forIn_cons, List.foldl_cons]
    split <;> exact ih _

@[csimp] private theorem block_eq_fast : block = blockFast := by
  funext ir blk s
  unfold block blockFast
  dsimp only
  refine congrArg (fun r : Id (State × List Frame × UInt8) => r.1) ?_
  refine congrArg (forIn (m := Id) [:max 1 blk.slices.size] (s, ([] : List Frame), (13 : UInt8))) ?_
  funext si st
  obtain ⟨s, frames, fx⟩ := st
  dsimp only
  generalize (if blk.slices.isEmpty = true then
      ({ startPc := blk.startPc, endPc := blk.endPc, cuConsumedBefore := 0,
         sliceCu := blk.blockMaxCu, kind := SliceKind.plain } : MachSlice)
    else blk.slices[si]!) = sl
  generalize hB : (fun (x : Nat) (st : Scan) => (_ : Id (ForInStep Scan))) = B
  have step : ∀ i s frames fx defs pc, B i (s, frames, fx, defs, pc) =
      if pc ≥ sl.endPc.toNat then pure (.done (s, frames, fx, defs, pc))
      else scanSlot blk si pc (ir.getSlot pc) defs frames fx s fun s frames fx defs =>
        pure (.yield (s, frames, fx, defs, pc + (ir.getSlot pc).slotStride)) := by
    intro i s frames fx defs pc
    rw [← hB]
    dsimp only
    by_cases hp : pc ≥ sl.endPc.toNat
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte, scanSlot]
      generalize ir.getSlot pc = op
      generalize (LoopSuperblock.written op &&& IrOpView.regBit 10 != 0) = hw
      cases hw <;> simp only [↓reduceIte, Bool.false_eq_true] <;> cases op <;> try rfl
      all_goals
        rename_i w a b
        first
          | (cases w <;> rfl)
          | (dsimp only; split <;> rfl)
          | (cases w <;> first | rfl | (dsimp only; split <;> first | rfl | exact forIn_foldl ..))
          | (rename_i k _ _ _ _ _ _; cases k <;> rfl)
  have walk : ∀ s frames fx, ∃ pc', (forIn [sl.startPc.toNat:sl.endPc.toNat]
      (s, frames, fx, (0 : UInt16), sl.startPc.toNat) B : Id Scan) =
        (let r := scanSlots ir blk si sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat)
          sl.startPc.toNat 0 frames fx s
         pure (r.1, r.2.1, r.2.2.1, r.2.2.2, pc')) := by
    intro s frames fx
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa [Std.Legacy.Range.size] using scanSlots_eq ir blk si sl.endPc.toNat B step
      (List.range' sl.startPc.toNat (sl.endPc.toNat - sl.startPc.toNat) 1) s frames fx 0 sl.startPc.toNat
  obtain ⟨g, walk⟩ : ∃ g : State → List Frame → UInt8 → Nat, ∀ s frames fx,
      (forIn [sl.startPc.toNat:sl.endPc.toNat]
        (s, frames, fx, (0 : UInt16), sl.startPc.toNat) B : Id Scan) =
      (let r := scanSlots ir blk si sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat)
        sl.startPc.toNat 0 frames fx s
       pure (r.1, r.2.1, r.2.2.1, r.2.2.2, g s frames fx)) :=
    ⟨fun s frames fx => (walk s frames fx).choose, fun s frames fx => (walk s frames fx).choose_spec⟩
  simp only [walk, pure_bind]
  repeat' split
  all_goals first | rfl | simp_all

#trjitt_verify_axioms block_eq_fast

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

/-- `p` holds below `n`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

/-- Nothing would be read from a vector register twice: the only slices with window checks are comparisons of two keys, and no slot loads from the
    frame. The slots are looked at only if the slices pass. -/
def idle (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) : Bool :=
  allBelow (fun i => (getBlock i).slices.all fun sl => match sl.kind, ir.getSlot sl.startPc.toNat with
    | .plain, _ => true
    | _, .macroOp .pubkeyEqBranch .. => true
    | _, _ => false) n &&
  allBelow (fun pc => match ir.getSlot pc with
    | .fastFrameLoad .. => false
    | _ => true) ir.numSlots

/-- The plan the emitter follows. A comparison checks its windows anew: no certificate of the simulation goes past one. -/
def planFor (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry) : Plan :=
  if idle ir n getBlock then Array.replicate ir.numSlots {} else plan ir n getBlock edges

end Trjitt.Backend.X64Xmm
