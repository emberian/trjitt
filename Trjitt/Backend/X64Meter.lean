import Trjitt.Backend.MachPlan
import Trjitt.Backend.X64EmitOps
import Trjitt.Ir.PackedSem

/-!
# The meter's plan on x86-64

`r15` less the units the guest has left may be any constant known at each place. `phi` is that constant at a block's label. All blocks that
a branch can reach agree on it, and it is 0 at callee entries, behind calls and system calls, and at every exit. A block whose two ends differ
by its own cost needs no instruction. So blocks are the edges of a graph and places its nodes, and the blocks of a spanning tree run free
(Knuth's counter placement); the heaviest go free first.

`make` finds such a plan, and nothing is proved about it. `check` decides whether a plan is right (`X64MeterCheck`), and `checked` falls
back to a plan in which every block pays for itself and looks.
-/

namespace Trjitt.Backend.X64Emit.Meter

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64EmitOps

structure At where
  phi    : Int := 0      -- `r15` less the guest's units, at the label
  charge : Int := 0      -- taken from `r15` at the head
  test   : Bool := false -- leave when the units have run out
  sure   : Nat := 0      -- a guest with fewer units than this at the label runs out in this block, and meets no fault before
  -- the certificate, for `check`
  run    : Nat := 0      -- at most so many units since the last test or the function's entry, at the label
  out    : Nat := 0      -- the same at any exit of the function; one number for the function
  leaf   : Bool := false -- no block of the function calls
  deriving Inhabited

/-- What is paid at the head beyond what the guest had used there. -/
@[inline] def At.paid (m : At) : Int := m.charge - m.phi

/-- How a block ends. -/
inductive End where
  | jump (t : Nat) | cond (t e : Nat) | call (t ret : Nat) | host (ret : Nat) | callx (ret : Nat) | exit
  deriving Inhabited

/-- The least an operation charges when it goes on. -/
def minCuOf : IrOpView → Nat
  | .macroOp _ _ ct ca .. => min (decodeMacroCuX64 ct) (decodeMacroCuX64 ca)
  | op => op.maxCu

/-- Whether an operation can end the run otherwise than for want of units. Calls and exits are asked only as the last of a block, where a guest
    without units does not get to the call. -/
def mayFault : IrOpView → Bool
  | .ldx .. | .stx .. | .stImm .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .empty => true
  | .alu64Imm a .. | .alu64Reg a .. | .alu32Imm a .. | .alu32Reg a .. | .fusedCmpBranch _ _ a .. => a == .div || a == .mod || a == .sdiv || a == .smod
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- The end of a block whose last operation is `op`, at `pc`. -/
def endOf (op : IrOpView) (pc endPc : Nat) : End :=
  match op with
  | .ja off => .jump (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => .cond (jumpTargetPc pc off) endPc
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => .cond (jumpTargetPc (pc + 1) off) endPc
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 => .cond ((pc : Int) + span.toNat + (Int16.ofUInt16 arg1.toUInt16).toInt).toNat endPc
  | .callImm t => .call t.toNat endPc
  | .callSyscall _ => .host endPc
  | .callReg _ => .callx endPc
  | .exit | .empty => .exit
  | _ => .jump endPc

/-- How a block ends, and the units up to its first fault or its end, whichever is less. -/
def scan (ir : PackedIrProg) (endPc : Nat) : Nat → Nat → Nat → Option Nat → End × Nat
  | 0, _, cu, sure => (.jump endPc, sure.getD cu)
  | fuel + 1, pc, cu, sure =>
    let op := ir.getSlot pc
    let sure := if sure.isNone && mayFault op then some (cu + 1) else sure
    let cu := cu + minCuOf op
    let next := pc + op.slotSpan
    if next < endPc then scan ir endPc fuel next cu sure else (endOf op pc endPc, sure.getD cu)

def scanOf (ir : PackedIrProg) (h : X64Stream.Header) : End × Nat :=
  scan ir h.endPc.toNat (h.endPc.toNat - h.startPc.toNat + 1) h.startPc.toNat 0 none

/-- Union-find in which every node knows its constant against its root, and every root the range of its nodes. -/
structure Uf where
  up : Array Nat
  d  : Array Int
  lo : Array Int
  hi : Array Int

def Uf.find (u : Uf) (x : Nat) : Nat × Int := Id.run do
  let mut x := x
  let mut s : Int := 0
  for _ in [0:64] do
    let p := u.up[x]!
    if p == x then break
    s := s + u.d[x]!
    x := p
  return (x, s)

/-- Ask for `phi a - phi b = c`; false when they already differ otherwise, or the range grew past `room`. Ranks are kept by size of range slot. -/
def Uf.join (u : Uf) (rank : Array Nat) (a b : Nat) (c : Int) (room : Option Int) : Uf × Array Nat × Bool :=
  let (ra, sa) := u.find a
  let (rb, sb) := u.find b
  if ra == rb then (u, rank, sa - sb == c) else
  -- phi ra - phi rb
  let o := sb + c - sa
  let lo := min u.lo[rb]! (u.lo[ra]! + o)
  let hi := max u.hi[rb]! (u.hi[ra]! + o)
  let wide : Bool := match room with | some r => decide (hi - lo > r) | none => false
  if wide then (u, rank, false) else
  let ⟨up, d, los, his⟩ := u
  if rank[ra]! ≤ rank[rb]! then
    let k := rank[rb]!
    let bump := rank[ra]! == k
    (⟨up.set! ra rb, d.set! ra o, los.set! rb lo, his.set! rb hi⟩, if bump then rank.set! rb (k + 1) else rank, true)
  else
    (⟨up.set! rb ra, d.set! rb (-o), los.set! ra (lo - o), his.set! ra (hi - o)⟩, rank, true)

/-- How far apart the constants of a function may lie. -/
def room : Int := 400

/-- No path of more units than this runs without a test. -/
def bound : Nat := 1024

/-- Weight first, then position. -/
def heavier (a b : Nat × Nat) : Bool := a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)

def insertHeavy (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: l => if heavier x y then x :: y :: l else y :: insertHeavy x l

/-- The keys, the heaviest first. A short array is sorted by insertion, which the kernel can compute too. -/
def heaviest (keys : Array (Nat × Nat)) : Array (Nat × Nat) :=
  if keys.size ≤ 32 then (keys.toList.foldl (fun l x => insertHeavy x l) []).toArray else keys.qsort heavier

def make (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At := Id.run do
  let n := hs.size
  let numSlots := ir.numSlots
  let none32 : UInt32 := 0xFFFFFFFF
  let mut idx := Array.replicate (numSlots + 1) none32
  for i in [0:n] do idx := idx.set! hs[i]!.startPc.toNat i.toUInt32
  let blockAt := fun (idx : Array UInt32) (pc : Nat) => let v := idx[pc]?.getD none32; if v == none32 then n else v.toNat
  -- positions in slot order
  let mut order := Array.emptyWithCapacity n
  for pc in [0:numSlots] do
    let i := idx[pc]!
    if i != none32 then order := order.push i.toNat
  let mut ends := Array.emptyWithCapacity n
  let mut mins := Array.emptyWithCapacity n
  for i in [0:n] do
    let h := hs[i]!
    let (e, m) := scanOf ir h
    ends := ends.push e
    mins := mins.push m
  -- loops, by position; functions, by local edges
  let mut header := Array.replicate n false
  let mut depth := Array.replicate (n + 1) (0 : Int)
  let mut pos := Array.replicate (n + 1) n
  for k in [0:n] do pos := pos.set! order[k]! k
  let mut fn : Uf := ⟨Array.range n, Array.replicate n 0, Array.replicate n 0, Array.replicate n 0⟩
  let mut fr := Array.replicate n 0
  let succs : End → List Nat := fun e => match e with
    | .jump t => [t] | .cond t e => [t, e] | .call _ r | .host r | .callx r => [r] | .exit => []
  for i in [0:n] do
    for t in succs ends[i]! do
      let j := blockAt idx t
      if j < n then
        if pos[j]! ≤ pos[i]! then
          header := header.set! j true
          depth := (depth.modify pos[j]! (· + 1)).modify (pos[i]! + 1) (· - 1)
        let (f, r, _) := fn.join fr i j 0 none
        fn := f; fr := r
  let mut calls := Array.replicate n false
  let mut size := Array.replicate n 0
  for i in [0:n] do
    let r := (fn.find i).1
    size := size.modify r (· + hs[i]!.blockMaxCu.toNat)
    match ends[i]! with
    | .call .. | .callx _ => calls := calls.set! r true
    | _ => pure ()
  -- tests
  let isCallee := fun (i : Nat) => callee hs[i]!.startPc.toNat
  let mut test := Array.replicate n false
  for i in [0:n] do
    let r := (fn.find i).1
    let cx := match ends[i]! with | .callx _ => true | _ => false
    if header[i]! || cx || (isCallee i && (calls[r]! || size[r]! > bound)) then test := test.set! i true
  let mut run := Array.replicate n 0
  let mut est := Array.replicate n 0
  let mut dep : Int := 0
  let mut weight := Array.replicate n 0
  for i in order do
    let cost := hs[i]!.blockMaxCu.toNat
    let e := ends[i]!
    let own := match e with
      | .call t _ =>
        let j := blockAt idx t
        if j < n && !test[j]! then size[(fn.find j).1]! else 0
      | _ => 0
    let mut before := if test[i]! then 0 else run[i]!
    if !test[i]! && before + cost + own > bound then
      test := test.set! i true
      before := 0
    let after := match e with | .host _ => 0 | _ => before + cost + own
    -- how often, roughly
    dep := dep + depth[pos[i]!]!
    let f := if isCallee i || est[i]! == 0 then max est[i]! 65536 else est[i]!
    weight := weight.set! i (if test[i]! then 0 else f <<< (3 * (min dep 4).toNat))
    let part := match e with | .cond .. => max 1 (f / 2) | _ => f
    for t in succs e do
      let j := blockAt idx t
      if j < n && pos[j]! > pos[i]! then
        run := run.modify j (max after)
        est := est.modify j (· + part)
  -- agreements: node i is block i's label, n + i its end, 2n is 0
  let z := 2 * n
  let mut u : Uf := ⟨Array.range (z + 1), Array.replicate (z + 1) 0, Array.replicate (z + 1) 0, Array.replicate (z + 1) 0⟩
  let mut rk := Array.replicate (z + 1) 0
  let entry := blockAt idx ir.entryPc
  for i in [0:n] do
    let node := fun (t : Nat) => let j := blockAt idx t; if j < n then j else z
    let pairs : List (Nat × Nat) := match ends[i]! with
      | .jump t => [(n + i, node t)]
      | .cond t e => [(n + i, node t), (n + i, node e)]
      | .call _ r | .host r | .callx r => [(n + i, z), (node r, z)]
      | .exit => [(n + i, z)]
    let pairs := if isCallee i || i == entry then (i, z) :: pairs else pairs
    for (a, b) in pairs do
      let (u', rk', _) := u.join rk a b 0 none
      u := u'; rk := rk'
  -- the heaviest blocks go free first
  let keys := (Array.range n).map fun i => (weight[i]!, i)
  let sorted := heaviest keys
  let mut free := Array.replicate n false
  for (_, i) in sorted do
    let (u', rk', ok) := u.join rk (n + i) i (Int.ofNat hs[i]!.blockMaxCu.toNat) (some room)
    u := u'; rk := rk'
    free := free.set! i ok
  let (zr, zs) := u.find z
  let phiOf := fun (u : Uf) (v : Nat) => let (r, s) := u.find v; if r == zr then s - zs else s
  let mut out := Array.emptyWithCapacity n
  for i in [0:n] do
    let a := phiOf u i
    let b := phiOf u (n + i)
    -- a - charge + cost = b
    let charge := if free[i]! then 0 else a + Int.ofNat hs[i]!.blockMaxCu.toNat - b
    let f := (fn.find i).1
    let anyCall := calls[f]!
    out := out.push { phi := a, charge := charge, test := test[i]!, sure := mins[i]!, run := run[i]!, out := size[f]!, leaf := (anyCall == false) }
  return out

/-- No constant is further from 0 than this. -/
def reach : Nat := 2 ^ 20

/-- The block that starts at `pc`, or `n`. -/
def blockAt (idx : Array Nat) (n pc : Nat) : Nat := idx[pc]?.getD n

/-- The largest `run` at which a way may come to block `k`. -/
def At.room (k : At) (after : Nat) : Bool := k.test || decide (after ≤ k.run)

/-- Block `i` of a right plan: the constants agree on every way out of it, and `run` grows by the cost of each block without a test. -/
def blockOk (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ms : Array At) (idx : Array Nat) (i : Nat) : Bool :=
  let n := hs.size
  let h := hs[i]!
  let m := ms[i]!
  let cost := h.blockMaxCu.toNat
  let es := scanOf ir h
  let behind : Int := m.phi - m.charge + cost
  let before := if m.test then 0 else m.run
  -- a way inside the function
  let step := fun (t after : Nat) =>
    let j := blockAt idx n t
    if j < n then
      let k := ms[j]!
      k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.room after
    else behind == 0
  blockAt idx n h.startPc.toNat == i && m.sure == es.2 && decide (0 < cost) && decide (before + cost ≤ bound) &&
  decide (m.phi.natAbs ≤ reach) && decide (m.charge.natAbs ≤ reach) &&
  decide (m.out ≤ 255 * ir.numSlots) &&
  (!(callee h.startPc.toNat || h.startPc.toNat == ir.entryPc) || m.phi == 0) &&
  (!callee h.startPc.toNat || m.test || (m.leaf && decide (m.out ≤ bound))) &&
  match es.1 with
  | .jump t => step t (before + cost)
  | .cond t e => step t (before + cost) && step e (before + cost)
  | .call t r =>
    let j := blockAt idx n t
    let own := if j < n && !ms[j]!.test then ms[j]!.out else 0
    !m.leaf && behind == 0 && step r (before + cost + own)
  | .callx r => !m.leaf && m.test && behind == 0 && step r (before + cost)
  | .host r => behind == 0 && step r 0
  | .exit => behind == 0 && (!m.leaf || decide (before + cost ≤ m.out))

/-- Whether the plan is right. There is no way round without a test, and none of more than `bound` units. -/
def check (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ms : Array At) : Bool :=
  let idx := Nat.fold hs.size (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size)
  ms.size == hs.size && Nat.all hs.size fun i _ => blockOk ir hs callee ms idx i

/-- Every block pays for itself and looks. -/
def plain (ir : PackedIrProg) (hs : Array X64Stream.Header) : Array At :=
  hs.map fun h => { charge := h.blockMaxCu.toNat, test := true, sure := (scanOf ir h).2 }

def checked (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) : Array At :=
  let ms := make ir hs callee
  if check ir hs callee ms then ms else plain ir hs

end Trjitt.Backend.X64Emit.Meter
