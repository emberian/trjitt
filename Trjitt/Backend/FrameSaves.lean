/- SPDX-License-Identifier: Apache-2.0 -/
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

/-- The same for the program's text, which runs from where a `callx` lands inside a block up to the next block. A call it
    makes leaves the return address of slot `pc` too. -/
def textFits (p : PackedIrProg) (M : Nat → UInt8) (pc : Nat) : Bool :=
  p.isLeader pc || p.getSlot pc == .empty ||
  match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
  | .error _ => true
  | .ok i =>
    let op := IrOpView.ofInsn i
    fits p M pc op &&
    match op with
    | .callImm u => if p.isLeader u.toNat then decide (count (M u.toNat) ≤ site p M (pc + 1)) else site p M (pc + 1) == 5
    | .callReg _ => site p M (pc + 1) == 5
    | _ => true

/-- Every slot from `pc` down passes. -/
def checkFrom (p : PackedIrProg) (M : Nat → UInt8) (text : Bool) : Nat → Bool
  | 0 => true
  | pc + 1 =>
    let op := p.getSlot pc
    if fits p M pc op && (!text || textFits p M pc) then checkFrom p M text pc else false

/-- **The codes `M` are right for `p`.** -/
def check (p : PackedIrProg) (M : Nat → UInt8) (text : Bool) : Bool := outer (M p.entryPc) && checkFrom p M text p.numSlots

/-! ## 3. A proposal -/

/-- Pieces of straight code, what each writes, and the branches between them. -/
structure Pieces where
  /-- The piece of each slot. -/
  piece  : Array UInt32
  writes : Array Nat
  /-- From a piece to a slot. -/
  edges  : Array (UInt32 × Nat)
  callx  : Bool

/-- Cut the text behind every operation that control does not run past. -/
def cut (p : PackedIrProg) : Nat → Nat → Bool → Pieces → Pieces
  | 0, _, _, s => s
  | n + 1, pc, new, ⟨piece, writes, edges, callx⟩ =>
    let op := p.getSlot pc
    let writes := if new then writes.push 0 else writes
    let k := writes.size - 1
    let writes := writes.modify k (max (touch op))
    let id := k.toUInt32
    let (edges, new) := match op with
      | .ja _ => ((next pc op).foldl (fun es i => es.push (id, i)) edges, true)
      | .exit => (edges, true)
      | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .macroOp .. =>
        ((next pc op).foldl (fun es i => es.push (id, i)) edges, false)
      | _ => (edges, false)
    cut p n (pc + 1) new ⟨piece.push id, writes, edges, callx || op matches .callReg _⟩

/-- The first piece of those that are connected to `r`, halving the way there. -/
def root (up : Array UInt32) : Nat → UInt32 → Array UInt32 × UInt32
  | 0, r => (up, r)
  | n + 1, r =>
    let q := up[r.toNat]!
    if q == r then (up, r) else
      let g := up[q.toNat]!
      root (up.set! r.toNat g) n g

/-- Connect the two ends of every branch. -/
def connect (piece : Array UInt32) (edges : Array (UInt32 × Nat)) (up : Array UInt32) : Array UInt32 :=
  edges.foldl (init := up) fun up (a, i) =>
    if i < piece.size then
      let (up, a) := root up up.size a
      let (up, b) := root up up.size piece[i]!
      if a == b then up else if a < b then up.set! b.toNat a else up.set! a.toNat b
    else up

/-- Codes for the slots of `p`, and whether it has a `callx`. -/
def find (p : PackedIrProg) : ByteArray × Bool := Id.run do
  let n := p.numSlots
  if n == 0 || p.entryPc >= n then return (.empty, false)
  let s := cut p n 0 true ⟨Array.mkEmpty n, #[], #[], false⟩
  let size := s.writes.size
  let mut writes := s.writes
  let mut edges := s.edges
  if s.callx then
    for pc in [0:n] do
      if !p.isLeader pc && p.getSlot pc != .empty then
        match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
        | .error _ => pure ()
        | .ok insn =>
          let rop := IrOpView.ofInsn insn
          let pid := s.piece[pc]!
          writes := writes.modify pid.toNat (max (touch rop))
          edges := (next pc rop).foldl (fun es j => es.push (pid, j)) edges
          match rop, p.getSlot pc with
          | .callImm u, .callImm v =>
            if (!p.isLeader u.toNat || u != v) && v.toNat < n then
              writes := writes.modify s.piece[v.toNat]!.toNat (max 5)
          | .callReg _, .callImm v =>
            if v.toNat < n then
              writes := writes.modify s.piece[v.toNat]!.toNat (max 5)
          | _, _ => pure ()
  let mut up := connect s.piece edges (Array.ofFn (n := size) fun i => i.val.toUInt32)
  let mut code : Array UInt8 := .replicate size 0
  for k in [0:size] do
    let (up', r) := root up size k.toUInt32
    up := up'
    code := code.modify r.toNat fun c => max c (writes[k]!).toUInt8
  let (up', r) := root up size s.piece[p.entryPc]!
  up := up'
  code := code.modify r.toNat (· + 8)
  let mut out := ByteArray.emptyWithCapacity n
  for pc in [0:n] do
    let (up', r) := root up size s.piece[pc]!
    up := up'
    out := out.push code[r.toNat]!
  return (out, s.callx)

/-- Slot by slot, whether there is a `callx`. -/
def hasCallx (p : PackedIrProg) : Nat → Bool
  | 0 => false
  | pc + 1 => (p.getSlot pc matches .callReg _) || hasCallx p pc

/-- **The codes of a program.** The empty table is `all` for every slot. -/
def frameSaves (p : PackedIrProg) : ByteArray :=
  let (codes, callx) := find p
  if check p (codeAt codes) callx && (callx || !hasCallx p p.numSlots) then codes else .empty

end Trjitt.Backend.FrameSaves
