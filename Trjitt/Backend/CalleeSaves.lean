import Trjitt.Backend.Reach

/-!
# What a direct callee leaves alone

A direct call has to save the caller's `r6..r9` and frame pointer only where the callee writes them. `calleeSaves p`
bounds, for every slot, the registers the program writes from that slot on until it returns out of the function: over
branches, over direct calls and what follows them. An indirect call may do anything, and so may a syscall to `r6..r9`.

The text is cut into regions at the targets of direct calls, one bound a region, so the fixpoint runs over the edges
between regions and not over the slots. `CalleeSavesSound` proves what the bounds say about a run.
-/

namespace Trjitt.Backend.CalleeSaves

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. One slot -/

/-- Everything: bits 0 to 3 are `r6..r9`, bit 4 is `r10`. -/
abbrev full : UInt8 := 0x1F

/-- Register `r6 + k` is in `m`. -/
def hit (m : UInt8) (k : Nat) : Bool := m.toBitVec.getLsbD k

/-- The bit of register `r`, none for `r0..r5`. -/
@[inline] def bitOf (r : Reg) : UInt8 :=
  if r == 6 then 1 else if r == 7 then 2 else if r == 8 then 4 else if r == 9 then 8 else if r == 10 then 16 else 0

/-- The callee-saved registers an operation may write itself. A call pushes a record and writes none. -/
def touch : IrOpView → UInt8
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .endian _ d | .lddw d _ | .ldx _ d _ _
  | .fastFrameLoad _ d _ | .fastWinLoad _ _ d _ _ _ | .fusedCmpBranch _ _ _ _ d _ _ _ _ => bitOf d
  | .frameBump _ => 16
  | .callSyscall _ => 0x0F
  | .callReg _ => full
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .winLoadPair64 => bitOf r1 ||| bitOf r2
    | .u128Add | .u128Sub => bitOf r0 ||| bitOf r1
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => bitOf r0
  | _ => 0

/-! ## 2. Regions -/

/-- The targets of direct calls. -/
def markTargets (p : PackedIrProg) : Nat → BitSet → BitSet
  | 0, bs => bs
  | pc + 1, bs => markTargets p pc (match p.getSlot pc with | .callImm t => bs.set t.toNat | _ => bs)

/-- The region of each slot: a new one starts at every marked slot. -/
def numberRegions (marks : BitSet) : Nat → Nat → UInt32 → Array UInt32 → Array UInt32
  | 0, _, _, regs => regs
  | n + 1, pc, cur, regs =>
    let cur := if marks.test pc then cur + 1 else cur
    numberRegions marks n (pc + 1) cur (regs.push cur)

/-- The bounds of a program, region by region. -/
structure Table where
  region : Array UInt32
  bound  : Array UInt8

/-- The bound at slot `pc`. -/
@[inline] def Table.at (T : Table) (pc : Nat) : UInt8 := T.bound[T.region[pc]!.toNat]!

/-- `b` joins the bound of region `r`. -/
@[inline] def join (m : Array UInt8) (r : Nat) (b : UInt8) : Array UInt8 := m.set! r (m[r]! ||| b)

/-- Region `a` passes on to region `b`. -/
@[inline] def link (a b : UInt32) (es : Array (UInt32 × UInt32)) : Array (UInt32 × UInt32) :=
  if a == b then es else es.push (a, b)

/-- The links from region `a` to the regions of some slots. Behind the last slot nothing runs. -/
def links (n : Nat) (reg : Array UInt32) (a : UInt32) (l : List Nat) (es : Array (UInt32 × UInt32)) :
    Array (UInt32 × UInt32) :=
  l.foldl (fun es i => if i < n then link a reg[i]! es else es) es

/-- A `callx` may land in front of a direct call inside a block, and then the program's text makes the call. If the text
    calls something else than slot `t`, the return address stands for both. -/
def rawCall (p : PackedIrProg) (reg : Array UInt32) (pc : Nat) (t : UInt32) (m : Array UInt8)
    (es : Array (UInt32 × UInt32)) : Array UInt8 × Array (UInt32 × UInt32) :=
  match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
  | .error _ => (m, es)
  | .ok i => match IrOpView.ofInsn i with
    | .callImm u => if p.isLeader u.toNat then (m, links p.numSlots reg reg[t.toNat]! [u.toNat] es)
        else (join m reg[t.toNat]!.toNat full, es)
    | .callReg _ => (join m reg[t.toNat]!.toNat full, es)
    | _ => (m, es)

/-- What each region writes itself, and where it leads. -/
def scan (p : PackedIrProg) (reg : Array UInt32) : Nat → Array UInt8 → Array (UInt32 × UInt32) →
    Array UInt8 × Array (UInt32 × UInt32)
  | 0, m, es => (m, es)
  | pc + 1, m, es =>
    let op := p.getSlot pc
    let m := join m reg[pc]!.toNat (touch op)
    let es := links p.numSlots reg reg[pc]! (Reach.successors pc op) es
    match op with
    | .callImm t => let r := rawCall p reg pc t m es; scan p reg pc r.1 r.2
    | _ => scan p reg pc m es

/-! ## 3. The fixpoint -/

/-- One pass over the links, and whether it changed a bound. -/
def pass (es : Array (UInt32 × UInt32)) : Nat → Array UInt8 → Bool → Array UInt8 × Bool
  | 0, m, ch => (m, ch)
  | k + 1, m, ch =>
    let e := es[k]!
    let old := m[e.1.toNat]!
    let new := old ||| m[e.2.toNat]!
    if new == old then pass es k m ch else pass es k (m.set! e.1.toNat new) true

/-- Passes until one changes nothing. Every other pass adds a bit to some bound, so the passes given suffice; with none
    left the answer is that everything is written, which holds of any program. -/
def settle (es : Array (UInt32 × UInt32)) : Nat → Array UInt8 → Array UInt8
  | 0, m => .replicate m.size full
  | n + 1, m => let r := pass es es.size m false; if r.2 then settle es n r.1 else r.1

/-- **The bounds of a program.** -/
def calleeSaves (p : PackedIrProg) : Table :=
  let n := p.numSlots
  let reg := numberRegions (markTargets p n (.empty n)) n 0 0 (Array.mkEmpty n)
  let size := reg[n - 1]!.toNat + 1
  let r := scan p reg n (.replicate size 0) #[]
  ⟨reg, settle r.2 (8 * size + 1) r.1⟩

/-- **What a call of slot `t` saves**, as bits. The frame pointer moves with the call itself where frames have a fixed size. -/
@[inline] def Table.saved (T : Table) (p : PackedIrProg) (t : Nat) : UInt8 :=
  if callFrameBump p.version p.cfg == 0 then T.at t else T.at t ||| 16

end Trjitt.Backend.CalleeSaves
