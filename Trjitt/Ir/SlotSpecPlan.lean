-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhase
import Trjitt.Ir.SlotSpecBehind

/-!
# Finding phases (`Trjitt.Ir.SlotSpec`, untrusted)

`planPhases` explores a program like `SlotSpecialize.plan`. Wherever a stretch begins that every call goes through alike, it writes a stub with what the stretch leaves
behind into slots nobody reaches, and goes on behind it. Nothing here is trusted: `certPhases` checks the result.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend Trjitt.Ir.SlotSpecialize
open Trjitt.Decompile.FissionCert (byteOf)

/-! ## 1. How far a phase goes -/

/-- A step of the scan: what `skipStep` allows, as far as the marks tell. -/
def scanStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B : PackedIrProg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  match B.getSlot t.pc with
  | .callSyscall h =>
    if !allow h || isCpiHash h || stopsRun h then none
    else if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE then
      if T.reg 1 || T.reg 2 || T.reg 3 || t.getReg 3 == 0 then none else M h { t with pc := t.pc + 1 } T
    else if h == SYS_SOL_MEMSET then if T.reg 1 || T.reg 3 || t.getReg 3 == 0 then none else M h { t with pc := t.pc + 1 } T
    else if h == SYS_SOL_LOG then
      if T.reg 1 || T.reg 2 || (readKnown c.vm t.mem T (t.getReg 1) (t.getReg 2)).isNone then none else M h { t with pc := t.pc + 1 } T
    else if h == SYS_SOL_MEMCMP then
      if T.reg 1 || T.reg 2 || T.reg 3 || T.reg 4 || (readKnown c.vm t.mem T (t.getReg 1) (t.getReg 3)).isNone || (readKnown c.vm t.mem T (t.getReg 2) (t.getReg 3)).isNone then none
      else M h { t with pc := t.pc + 1 } T
    else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS || h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
      if T.reg 4 || (pdaKnown c.vm { t with pc := t.pc + 1 } T (if h == SYS_SOL_CREATE_PROGRAM_ADDRESS then 16 else 15)).isNone then none else M h { t with pc := t.pc + 1 } T
    else if isTypedGetter h then M h { t with pc := t.pc + 1 } T
    else none
  | op => if t.pc < B.numSlots && !mayStop T op then cstepOp M B op t T else none

/-- Steps from `t` until something depends on a per-call value or the function returns; the last place at the call depth `d` of the start. -/
def reach (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B : PackedIrProg) (d : Nat) : Nat → Nat → VmState → Marks → Array Nat → Array Nat
  | 0, _, _, _, out => out
  | n + 1, i, t, T, out =>
    let op := B.getSlot t.pc
    if t.frames.size == d && (match op with | .exit => true | _ => false) then out else
    match scanStep c allow M B t T with
    | none => out
    | some (t, T) =>
      let bad := match op with
        | .alu64Reg .mov _ _ => false
        | .alu64Imm _ x _ | .alu64Reg _ x _ | .alu32Imm _ x _ | .alu32Reg _ x _ | .endian _ x => T.reg x
        | _ => false
      if bad then out else let e := t.frames.size == d; reach c allow M B d n (i + 1) t T (if e then out.push (i + 1) else out)

/-! ## 2. What it leaves behind -/

/-- One thing a stub does. Addresses are guest addresses. -/
inductive Act where
  | imm (w : MemWidth) (a : UInt64) (v : UInt64)
  | copy (w : MemWidth) (d s : UInt64)
  | put (w : MemWidth) (d : UInt64) (r : Nat)
  deriving Inhabited

inductive From where
  | keep
  | const (v : UInt64)
  | reg (r : Nat)
  | mem (w : MemWidth) (a : UInt64)
  deriving Inhabited, BEq

/-- The region and offset of a source position. -/
def Layout.find (l : Layout) (p : Nat) : Option (MemRegionId × Nat) :=
  if p < l.heap then some (.stack, p) else if p < l.input then some (.heap, p - l.heap) else if p < l.regs then some (.input, p - l.input) else none

def widthOf (n : Nat) : MemWidth := if n ≥ 8 then .b8 else if n ≥ 4 then .b4 else if n ≥ 2 then .b2 else .b1

/-- Addresses and bytes of a region that change: known ones in the widest pieces, copies in runs. -/
def regionActs (cfg : AgaveConfig) (l : Layout) (rid : MemRegionId) (base : Nat) (m0 m1 : GuestMem) (k0 k1 : ByteArray) (src : Array Nat) : Option (Array Act) := Id.run do
  let d0 := (getRegion m0 rid).data
  let d1 := (getRegion m1 rid).data
  let n := d1.size
  -- 0: unchanged and known, 1: known, to be written, 2: a copy, 3: unchanged and unknown
  let known (i : Nat) : Option UInt8 := if k1.get! i == 0 then some (d1.get! i) else let x := src.getD i 0; if x != 0 && x ≤ 256 then some (x - 1).toUInt8 else none
  let kind (i : Nat) : Nat := match known i with
    | some v => if k0.get! i == 0 && d0.get! i == v then 0 else 1
    | none => if src.getD i 0 == 257 + base + i then 3 else 2
  let mut out := #[]
  -- copies are written up to here
  let mut done := 0
  let mut q := 0
  while q < n / 8 do
    let i := 8 * q
    q := q + 1
    if readU64LE k0 i == 0 && readU64LE k1 i == 0 && readU64LE d0 i == readU64LE d1 i then continue
    let ks := (Array.range 8).map fun j => kind (i + j)
    if !ks.any fun k => k == 1 || k == 2 then continue
    let val (j w : Nat) : UInt64 := (List.range w).foldl (init := 0) fun v b => v ||| (((known (i + j + b)).getD 0).toUInt64 <<< (8 * b).toUInt64)
    let a := addrOf cfg m1 rid i
    if ks.all (· < 2) then
      let v := val 0 8
      if sext32To64 (Int32.ofUInt32 v.toUInt32) == v then out := out.push (.imm .b8 a v)
      else
        if ks.any (· == 1) (stop := 4) then out := out.push (.imm .b4 a (v &&& 0xffffffff))
        if ks.any (· == 1) (start := 4) then out := out.push (.imm .b4 (a + 4) (v >>> 32))
    else
      let mut j := 0
      while j < 8 do
        if ks[j]! == 1 then
          let mut w := 1
          for x in [4, 2] do
            if w == 1 && j % x == 0 && (List.range x).all fun b => ks[j + b]! < 2 then w := x
          out := out.push (.imm (widthOf w) (a + j.toUInt64) (val j w)); j := j + w
        else j := j + 1
      if ks.any (· == 2) then
        -- copies: runs of sources that follow each other, from any byte on
        j := if i < done then done - i else 0
        while j < 8 do
          if kind (i + j) == 2 then
            let x := src.getD (i + j) 0
            if x < 257 then return none
            let mut run := 1
            while run < 8 && i + j + run < n && kind (i + j + run) ≥ 2 && src.getD (i + j + run) 0 == x + run do run := run + 1
            let w := (widthOf run).bytes.toNat
            let p := x - 257
            match l.find p with
            | some (r2, o) => out := out.push (.copy (widthOf w) (a + j.toUInt64) (addrOf cfg m1 r2 o))
            | none =>
              if p < l.regs + 88 && (p - l.regs) % 8 == 0 then out := out.push (.put (widthOf w) (a + j.toUInt64) ((p - l.regs) / 8)) else return none
            j := j + w
            done := i + j
          else j := j + 1
  return some out

/-- Where a register gets its value from. -/
def regFrom (cfg : AgaveConfig) (l : Layout) (m : GuestMem) (r : Nat) (m0 m1 : Bool) (v0 v1 : UInt64) (s : Srcs) : Option From :=
  match wordOf m1 s v1 with
  | some v => some (if !m0 && v0 == v then .keep else .const v)
  | none =>
    let x := s.getD 0 0
    let run (w : Nat) : Bool := (List.range 8).all fun i => if i < w then s.getD i 0 == x + i else s.getD i 0 == 1
    if x < 257 then none
    else
      let p := x - 257
      match l.find p with
      | some (rid, o) =>
        let a := addrOf cfg m rid o
        if run 8 then some (.mem .b8 a) else if run 4 then some (.mem .b4 a) else if run 2 then some (.mem .b2 a) else if run 1 then some (.mem .b1 a) else none
      | none => if run 8 && p < l.regs + 88 && (p - l.regs) % 8 == 0 then (let q := (p - l.regs) / 8; some (if q == r then .keep else .reg q)) else none

/-- Instructions being written, and the addresses the scratch registers hold. -/
structure Asm where
  r10 : UInt64
  ops : Array IrOpView := #[]
  free : List Nat
  bs  : Option (Nat × UInt64) := none
  bd  : Option (Nat × UInt64) := none

namespace Asm

def near (b v : UInt64) : Option Int16 := if v - b < 32760 then some (Int16.ofNat (v - b).toNat) else if b - v ≤ 32768 && b ≥ v then some (Int16.ofInt (-(b - v).toNat)) else none

/-- A register and an offset for the address `a`. -/
def at' (s : Asm) (src : Bool) (a : UInt64) : Option (Asm × Reg × Int16) :=
  match near s.r10 a with
  | some o => some (s, 10, o)
  | none =>
    let try1 (b : Option (Nat × UInt64)) := b.bind fun (r, v) => (near v a).map fun o => (r.toUInt8, o)
    match try1 s.bs, try1 s.bd with
    | some (r, o), _ | _, some (r, o) => some (s, r, o)
    | none, none =>
      let cur := if src then s.bs else s.bd
      match cur, s.free with
      | some (r, _), f => some ({ s with ops := s.ops ++ constOps r.toUInt8 a, free := f, bs := if src then some (r, a) else s.bs, bd := if src then s.bd else some (r, a) }, r.toUInt8, 0)
      | none, r :: f => some ({ s with ops := s.ops ++ constOps r.toUInt8 a, free := f, bs := if src then some (r, a) else s.bs, bd := if src then s.bd else some (r, a) }, r.toUInt8, 0)
      | none, [] => none

def op (s : Asm) (o : IrOpView) : Asm := { s with ops := s.ops.push o }

end Asm

def Act.dst : Act → UInt64 × Nat
  | .imm w a _ | .copy w a _ | .put w a _ => (a, w.bytes.toNat)
def overlap (a : UInt64) (n : Nat) (b : UInt64) (m : Nat) : Bool := a < b + m.toUInt64 && b < a + n.toUInt64

/-- The instructions of a stub, or nothing when a value would have to be kept somewhere. -/
def stubOps (cfg : AgaveConfig) (t0 : VmState) (T0 : Marks) (a : Trail) : Except String (Array IrOpView) := do
  let l := layoutOf t0
  let m0 := t0.mem; let m1 := a.t.mem
  let need {α : Type} (o : Option α) (why : String) : Except String α := match o with | some x => .ok x | none => .error why
  let acts := (← need (regionActs cfg l .stack 0 m0 m1 T0.stack a.T.stack a.S.stack) "stack") ++ (← need (regionActs cfg l .heap l.heap m0 m1 T0.heap a.T.heap a.S.heap) "heap") ++
    (← need (regionActs cfg l .input l.input m0 m1 T0.input a.T.input a.S.input) "input")
  let regs ← (List.range 10).mapM fun r => need (regFrom cfg l m0 r (T0.reg r.toUInt8) (a.T.reg r.toUInt8) t0.regs[r]! a.t.regs[r]! (a.S.regs.getD r #[])) s!"register {r}"
  let regs := regs.toArray
  let isImm (x : Act) : Bool := match x with | .imm .. => true | _ => false
  let imms := acts.filter isImm
  let moves := acts.filter (!isImm ·)
  -- registers that are read, or keep an unknown or a known value they have
  let isSrc (r : Nat) : Bool := moves.any (fun x => match x with | .put _ _ q => q == r | _ => false) || regs.any (· == .reg r)
  -- a register that has a known value and keeps it may hold an address in between
  let lent (r : Nat) : Bool := regs[r]! == .keep && !T0.reg r.toUInt8
  let free := (List.range 10).filter (fun r => !(isSrc r) && regs[r]! != .keep) ++ (List.range 10).filter fun r => !(isSrc r) && lent r
  -- registers loaded from memory that is overwritten are loaded first
  let early := (List.range 10).filter fun r => match regs[r]! with
    | .mem w s => acts.any fun x => let (d, n) := x.dst; overlap d n s w.bytes.toNat
    | _ => false
  if early.any isSrc then throw "early"
  let s : Asm := { r10 := a.t.regs[10]!, free := free.filter (!early.contains ·) }
  let mut s := s
  for r in early do
    match regs[r]! with
    | .mem w x => let (s', b, o) ← need (s.at' true x) "base"; s := s'.op (.ldx w r.toUInt8 b o)
    | _ => pure ()
  -- copies, each before its source is overwritten
  let mut todo := moves.toList
  let mut fuel := moves.size
  let needData := moves.any fun x => match x with | .copy .. => true | _ => false
  let mut data := 0
  if needData then
    match s.free with
    | [] => throw "no data register"
    | r :: f => data := r; s := { s with free := f }
  while !todo.isEmpty do
    let clash (x : Act) : Bool := let (d, n) := x.dst
      todo.any fun y => match y with
        | .copy w d2 s2 => !(d2 == d) && overlap d n s2 w.bytes.toNat
        | _ => false
    let (now, later) := if moves.size > 64 then (todo, []) else todo.partition (!clash ·)
    if now.isEmpty then throw "cycle"
    for x in now do
      match x with
      | .copy w d y =>
        let (s1, b, o) ← need (s.at' true y) "base"
        let s1 := s1.op (.ldx w data.toUInt8 b o)
        let (s2, b, o) ← need (s1.at' false d) "base"
        s := s2.op (.stx w b data.toUInt8 o)
      | .put w d r => let (s1, b, o) ← need (s.at' false d) "base"; s := s1.op (.stx w b r.toUInt8 o)
      | _ => pure ()
    todo := later
    fuel := fuel - 1
    if fuel == 0 && !todo.isEmpty then throw "order"
  for x in imms do
    match x with
    | .imm w d v => let (s1, b, o) ← need (s.at' false d) "base"; s := s1.op (.stImm w b o (Int32.ofUInt32 v.toUInt32))
    | _ => pure ()
  -- the registers: moves first, then loads, then constants
  let mut left := (List.range 10).filter fun r => match regs[r]! with | .reg _ => true | _ => false
  for _ in [0:10] do
    for r in left do
      match regs[r]! with
      | .reg q => if !(left.any fun r2 => r2 != r && regs[r2]! == .reg r) then s := s.op (.alu64Reg .mov r.toUInt8 q.toUInt8); left := left.filter (· != r)
      | _ => pure ()
  if !left.isEmpty then throw "register cycle"
  for r in [0:10] do
    match regs[r]! with
    | .mem w x =>
      if !early.contains r then
        match Asm.near s.r10 x with
        | some o => s := s.op (.ldx w r.toUInt8 10 o)
        | none => s := ((constOps r.toUInt8 x).foldl Asm.op s).op (.ldx w r.toUInt8 r.toUInt8 0)
    | _ => pure ()
  for r in [0:10] do
    match regs[r]! with
    | .const v => s := (constOps r.toUInt8 v).foldl Asm.op s
    | .keep => if lent r && !s.free.contains r && free.contains r then s := (constOps r.toUInt8 a.t.regs[r]!).foldl Asm.op s
    | _ => pure ()
  return s.ops

/-! ## 3. Writing it down -/

/-- Jump from the pen to `to`, in hops if it is far. -/
def hops : Nat → Pen → Nat → Option Pen
  | 0, _, _ => none
  | n + 1, p, to =>
    match p.jump to with
    | some q => some q
    | none =>
      let mid := if to > p.pos then p.pos + 16000 else p.pos - 31000
      (p.seek 16000 mid).bind fun q => (p.jump q).bind fun p => hops n { p with pos := q } to

/-- How many jumps `hops` takes from `pos`. -/
def hopLen (p : Pen) (to : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, pos =>
    let off : Int := (to : Int) - (pos + 1)
    if -32768 ≤ off && off < 32768 then some 1
    else (p.seek 16000 (if to > pos then pos + 16000 else pos - 31000)).bind fun q => (hopLen p to n q).map (· + 1)

/-- No-ops of one unit until the stub that began at the count `n0` has taken `k` units, the way to `to` included. -/
def pay (to k n0 : Nat) : Nat → Pen → Option Pen
  | 0, _ => none
  | n + 1, p =>
    match hopLen p to 7 p.pos with
    | none => none
    | some h =>
      let used := p.n - n0 + 1 + h
      if used = k then some p else if used > k then none
      -- a long row leaves two slots free now and then, for the jump back to land on
      else if used % 12000 == 11999 && p.good (p.pos + 3) then (p.jump (p.pos + 3)).bind fun q => pay to k n0 n { q with pos := p.pos + 3 }
      else (p.write (.nop 1)).bind (pay to k n0 n)

/-- The stub of a phase from `pc` to `to` that costs `k`: the pen, and the steps the residual takes. Its units are paid with no-ops of one unit each, which compile to nothing.
The backends are not right for a no-op of several units in a block that cannot be paid for. -/
def writeStub (p : Pen) (pc to k : Nat) (ops : Array IrOpView) : Option (Pen × Nat × Nat) := do
  if k > 60000 then none
  let n0 := p.n
  -- the stubs of a copy lie behind it, as far away as a jump goes
  let at' ← p.seek 32500 (pc + 1)
  let q := { p with pos := at' }
  let entry := q.pos
  let q ← q.writes ops
  let q ← pay to k n0 (k + 1) q
  let q ← hops 7 q to
  let off : Int := (entry : Int) - (pc + 1)
  if !(-32768 ≤ off && off < 32768) then none
  return ({ q with R := q.R.setSlot pc (.ja (Int16.ofInt off)) }, q.n - n0 + 1, ops.size)

/-! ## 4. The template's own run -/

/-- What the run of the template tells: the pcs, the call depths, and where it depends on a per-call value. -/
structure Own where
  pcs   : Array Nat := #[]
  depth : Array Nat := #[]
  stop  : Array Bool := #[]
  taken : Array Bool := #[]
  /-- Steps the evaluator refuses. -/
  dead  : Array Bool := #[]
  /-- Compute units, without those of invocations. -/
  cost  : Array Nat := #[]

def markRange (T : Marks) (m : GuestMem) (a n : UInt64) : Marks :=
  let go (r : MemRegion) (mk : ByteArray) : ByteArray :=
    if a ≥ r.vaddr && (a - r.vaddr).toNat + n.toNat ≤ mk.size then n.toNat.fold (fun i _ k => k.set! ((a - r.vaddr).toNat + i) 1) mk else mk
  if a ≥ m.input.vaddr then { T with input := go m.input T.input } else if a ≥ m.heap.vaddr then { T with heap := go m.heap T.heap } else { T with stack := go m.stack T.stack }

/-- Run the template as a call, with the host's system calls, and keep marks along the way it goes. -/
def ownRun (host : SyscallHandler) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B : PackedIrProg) : Nat → VmState → Marks → Own → Own
  | 0, _, _, o => o
  | n + 1, s, T, o =>
    let op := B.getSlot s.pc
    let d := s.frames.size
    match stepPackedIr B host { vm := s } with
    | .cont q =>
      let v := q.vm
      let comp := match op with
        | .alu64Reg .mov _ _ => false
        | .alu64Imm _ x _ | .alu64Reg _ x _ | .alu32Imm _ x _ | .alu32Reg _ x _ | .endian _ x => T.reg x
        | _ => false
      let easy := (scanStep c allow M B s T).isSome && !comp
      let T' := match forkOff T op with
        | some _ => T
        | none =>
          match cstepOp M B op s T with
          | some (_, T') => T'
          | none =>
            match op with
            | .stx w r _ f | .stImm w r f _ => markRange T s.mem (s.getReg r + sextInt64 f.toInt) w.bytes
            | .callSyscall _ => (markRange T s.mem (s.getReg 1) (s.getReg 3)).setReg 0 true
            | .callImm _ | .callReg _ => T.call
            | _ => T
      let dead := (forkOff T op).isNone && (cstepOp M B op s T).isNone
      ownRun host c allow M B n v T' { pcs := o.pcs.push s.pc, depth := o.depth.push d, stop := o.stop.push (!easy), taken := o.taken.push (v.pc != s.pc + 1), dead := o.dead.push dead, cost := o.cost.push (match op with | .callSyscall h => if isCpiHash h then 1 else (s.cu - v.cu).toInt.toNat | _ => 1) }
    | _ => { pcs := o.pcs.push s.pc, depth := o.depth.push d, stop := o.stop.push false, taken := o.taken.push false, dead := o.dead.push false, cost := o.cost.push 1 }

/-- First and last slot of the function at `f`, without what it calls. -/
def extent (P : PackedIrProg) (f : Nat) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[f]
  let mut lo := f
  let mut hi := f
  while !todo.isEmpty do
    let p := todo.back!
    todo := todo.pop
    if p < P.numSlots && !seen.contains p then
      seen := seen.insert p
      lo := min lo p; hi := max hi (p + 1)
      match P.getSlot p with
      | .ja o => todo := todo.push (jumpTargetPc p o)
      | .jcc64Imm _ _ o _ | .jcc64Reg _ _ _ o | .jcc32Imm _ _ o _ | .jcc32Reg _ _ _ o => todo := (todo.push (jumpTargetPc p o)).push (p + 1)
      | .exit | .empty => pure ()
      | .callSyscall h => if !stopsRun h then todo := todo.push (p + 1)
      | .lddw _ _ => todo := todo.push (p + 2)
      | _ => todo := todo.push (p + 1)
  return (lo, hi + 1)

/-- A copy of a function. -/
structure Inst where
  lo : Nat
  hi : Nat
  /-- Where slot `lo` is copied to. -/
  at' : Nat
  /-- Units of the template's run in it and in what it calls without a copy. -/
  work : Nat := 0
  deriving Inhabited

/-- The copies: the program before phases are put in, the map back, the slots stubs may use, and what the template's run goes through. -/
structure Copies where
  G     : PackedIrProg
  φ     : Origin
  free  : BitSet
  own   : BitSet
  taken : BitSet
  dead  : BitSet
  entry : Nat
  insts : Array Inst
  /-- By step of the template's run: the slot of the residual. -/
  way   : Array Nat

def makeCopies (P : PackedIrProg) (o : Own) (limit : Nat) : Copies := Id.run do
  let n := P.numSlots
  let len := o.pcs.size
  -- for each step that enters a function: whether something stops before it returns
  let mut pre := #[0]
  for b in o.stop do pre := pre.push (pre.back! + if b then 1 else 0)
  let mut insts : Array Inst := #[]
  let mut keys : Std.HashMap (Nat × Nat) (Option Nat) := {}
  let mut size := 0
  -- the copy a call runs in, or `none'`
  let none' := 0xffffffff
  let mut stack : Array Nat := #[]
  let mut owner : Array Nat := #[]
  let mut calls : Array (Nat × Nat × Nat) := #[]
  -- where a call at step i returns
  let mut ret := Array.replicate len len
  let mut open_ : Array Nat := #[]
  for i in [0:len] do
    let d := o.depth[i]!
    while open_.size > d do ret := ret.set! open_.back! i; open_ := open_.pop
    if i + 1 < len && o.depth[i + 1]! > d then open_ := open_.push i
  let mk (f : Nat) (insts : Array Inst) : Array Inst := let (lo, hi) := extent P f; insts.push { lo, hi, at' := 0 }
  insts := mk o.pcs[0]! insts
  size := insts[0]!.hi - insts[0]!.lo
  stack := #[0]
  for i in [0:len] do
    let d := o.depth[i]!
    while stack.size > d + 1 do stack := stack.pop
    let me := stack.back!
    owner := owner.push me
    -- the steps of a clean call count for the copy it is called from
    if let some m := stack.findRev? (· != none') then insts := insts.modify m fun x => { x with work := x.work + o.cost[i]! }
    if i + 1 < len && o.depth[i + 1]! > d then
      let f := o.pcs[i + 1]!
      if me == none' then stack := stack.push none'
      else
        let clean := pre[ret[i]!]! == pre[i]!
        let k := (me, o.pcs[i]!)
        match keys[k]? with
        | some (some j) => stack := stack.push j
        | known =>
          if clean then stack := stack.push none'
          else if known.isSome then stack := stack.push none'
          else
            let next := mk f insts
            let sz := next.back!.hi - next.back!.lo
            if size + sz > limit || sz > 30000 then keys := keys.insert k none; stack := stack.push none'
            else
              insts := next; size := size + sz
              keys := keys.insert k (some (insts.size - 1)); stack := stack.push (insts.size - 1)
              calls := calls.push (me, o.pcs[i]!, insts.size - 1)
  -- lay them out, each with room for its stubs behind it
  let mut pos := n
  let mut tab : Array Nat := #[]
  let mut pens : Array (Nat × Nat) := #[]
  for j in [0:insts.size] do
    let x := insts[j]!
    insts := insts.set! j { x with at' := pos }
    for p in [x.lo:x.hi] do tab := tab.push p
    let room := 3 * x.work + (if x.work > 2000 then 12000 else 1000)
    for _ in [0:room] do tab := tab.push n
    pens := pens.push (pos + (x.hi - x.lo), room)
    pos := pos + (x.hi - x.lo) + room
  let grow := zeroByteArray (16 * (pos - n))
  let mut G : PackedIrProg := { P with numSlots := pos, slots := P.slots.extract 0 (16 * n) ++ grow, rawText := P.rawText ++ zeroByteArray (8 * (pos - n)), leaders := everywhere pos }
  let mut free := BitSet.empty pos
  for j in [0:insts.size] do
    let x := insts[j]!
    G := { G with slots := P.slots.copySlice (16 * x.lo) G.slots (16 * x.at') (16 * (x.hi - x.lo)) }
    for p in [pens[j]!.1 : pens[j]!.1 + pens[j]!.2] do free := free.set p; G := G.setSlot p .exit
  for (m, site, j) in calls do
    let x := insts[m]!
    let y := insts[j]!
    let f := match P.getSlot site with
      | .callImm g => g.toNat
      | _ => 0
    let f := if f != 0 then f else (Id.run do
      -- an indirect call: the function its copy was made for
      for i in [0:len] do if o.pcs[i]! == site && owner[i]! == m then return o.pcs[i + 1]!
      return 0)
    G := G.setSlot (x.at' + (site - x.lo)) (.callImm (y.at' + (f - y.lo)).toUInt32)
  let mut own := BitSet.empty pos
  let mut taken := BitSet.empty pos
  let mut dead := BitSet.empty pos
  let mut way := #[]
  for i in [0:len] do
    let m := owner[i]!
    let p := if m == none' then o.pcs[i]! else let x := insts[m]!; x.at' + (o.pcs[i]! - x.lo)
    way := way.push p
    own := own.set p
    if o.taken[i]! then taken := taken.set p
    if o.dead[i]! then dead := dead.set p
  return { G := { G with entryPc := way[0]! }, φ := ⟨n, tab⟩, free, own, taken, dead, entry := way[0]!, insts, way }

/-! ## 5. The exploration -/

/-- A conditional branch from `p` that leads to `to` when it is taken. -/
def redirect (p to : Nat) (op : IrOpView) : IrOpView :=
  let o := Int16.ofInt ((to : Int) - (p + 1))
  match op with
  | .jcc64Imm c d _ i => .jcc64Imm c d o i
  | .jcc64Reg c d r _ => .jcc64Reg c d r o
  | .jcc32Imm c d _ i => .jcc32Imm c d o i
  | .jcc32Reg c d r _ => .jcc32Reg c d r o
  | op => op

structure PlanAcc where
  pen    : Pen
  H      : Phases := {}
  bad    : BitSet
  own    : BitSet
  taken  : BitSet
  dead   : BitSet
  kept   : BitSet
  /-- Slots, and branches when taken, at which the residual gives up. -/
  cold   : BitSet
  coldT  : BitSet
  /-- Where a branch that gives up when taken leads. -/
  cuts   : Std.HashMap Nat Nat
  path   : BitSet
  starts : BitSet
  heads  : Heads
  headsI : Heads
  budget : Nat
  forksLeft : Nat
  /-- Ends of paths that may not bail out, with their return addresses. -/
  seeds  : Array (Array Nat) := #[]
  ends   : Array (Nat × Bool × List Nat) := #[]
  clash  : Array Nat := #[]
  forks  : Nat := 0
  joins  : Nat := 0
  saved  : Nat := 0
  targets : Array Nat := #[]
  notes  : Array String := #[]

/-- Put a phase of `n` steps at `x`. -/
def phaseOf (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (φ : Origin) (B : PackedIrProg) (x : PrefixState) (p : Pen) (H : Phases) (n : Nat) : Pen × Phases × Option PrefixState × Nat × String :=
  let y := φ.map x.t
  match phaseRun c allow M B n ⟨y, x.T, Prov.here x.t x.T, 0⟩ with
  | none => (p, H, none, n, "run")
  | some a =>
    match stubOps B.cfg y x.T a with
    | .error e => (p, H, none, n, e)
    | .ok ops =>
      if ops.size + ops.size / 2 + 16 > n then (p, H, none, n, s!"long {ops.size}") else
      -- both ends lie in one copy
      let to := x.t.pc + a.t.pc - y.pc
      if φ.at to != a.t.pc then (p, H, none, n, "end") else
      match writeStub p x.t.pc to a.k ops with
      | none => (p, H, none, n, "write")
      | some (q, m, _) =>
        match glue c allow M φ B q.R n m x with
        | some z => (q, H.insert x.t.pc (n, m), some z, n - ops.size, "")
        | none => ({ q with R := q.R.setSlot x.t.pc (B.getSlot y.pc) }, H, none, n, "glue")

/-- The longest phase at `x` that can be written down, if one pays. -/
def tryPhase (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (φ : Origin) (B : PackedIrProg) (x : PrefixState) (p : Pen) (H : Phases) (least : Nat) : Pen × Phases × Option PrefixState × Nat × String :=
  let ends := reach c allow M B x.t.frames.size 30000 0 (φ.map x.t) x.T #[]
  let rec go : List Nat → Pen → Phases → String → Pen × Phases × Option PrefixState × Nat × String
    | [], p, H, e => (p, H, none, ends.back?.getD 0, e)
    | k :: ks, p, H, e =>
      if k ≥ ends.size || ends[ends.size - 1 - k]! < least then go ks p H e else
      match phaseOf c allow M φ B x p H (ends[ends.size - 1 - k]!) with
      | (p, H, some z, r) => (p, H, some z, r)
      | (p, H, none, _, why) => go ks p H (if e == "" then why else e)
  go [0, 1, 2, 4, 7, 12, 20] p H ""

def planStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (φ : Origin) (B G : PackedIrProg) (least : Nat) (y : PhState) (acc : PlanAcc) : Except Unit (JoinExplore.Out PhState × PlanAcc) :=
  match arriveAt acc.heads acc.headsI y.inv y.x with
  | none => .ok (.done, acc)
  | some (⟨t, T⟩, heads, headsI) =>
    let acc := { acc with heads, headsI }
    let pc := t.pc
    let hot := decide (φ.n ≤ pc)
    let last := if hot && !acc.own.test pc then [2 * pc + 1] else y.last
    let leaf (acc : PlanAcc) : Except Unit (JoinExplore.Out PhState × PlanAcc) :=
      .ok (.done, { acc with ends := acc.ends.push (pc, y.inv, last), seeds := acc.seeds.push (t.frames.foldl (fun s f => s.push f.returnPc) #[pc]) })
    if isKept G acc.kept t then .ok (.done, acc)
    else if ¬ pc < G.numSlots ∨ acc.budget = 0 then leaf acc
    else if acc.cold.test pc then (if y.inv then .ok (.done, { acc with clash := acc.clash.push pc }) else .ok (.done, acc))
    else
      -- a cut branch is seen as the residual has it, as the check sees it: what is merged depends on the order of all paths
      let op := if acc.coldT.test pc then redirect pc (acc.cuts.getD pc 0) (G.getSlot pc) else G.getSlot pc
      let acc := { acc with budget := acc.budget - 1 }
      let plain (acc : PlanAcc) : Except Unit (JoinExplore.Out PhState × PlanAcc) :=
        let acc := { acc with path := acc.path.set pc }
        match forkOff T op with
        | some off =>
          if acc.forksLeft = 0 then leaf acc
          else
            let to := jumpTargetPc pc off
            let acc := { acc with forksLeft := acc.forksLeft - 1, forks := acc.forks + 1, heads := acc.heads.note G op t false, headsI := acc.headsI.note G op t false, starts := (acc.starts.set (pc + 1)).set to }
            let side := if hot && acc.own.test pc && !acc.taken.test pc then [2 * pc + 2] else last
            let e : PhState := ⟨⟨{ t with pc := pc + 1 }, T⟩, y.inv, last⟩
            .ok (.two ⟨⟨{ t with pc := to }, T⟩, y.inv, side⟩ e, acc)
        | none =>
          if stopsAt M op || ends G op t T then .ok (.done, acc)
          else
            let acc := { acc with heads := acc.heads.note G op t true, headsI := acc.headsI.note G op t true }
            let acc := match op with
              | .callReg r => let g := callxTarget B (t.getReg r); if T.reg r || acc.targets.contains g then acc else { acc with targets := acc.targets.push g }
              | _ => acc
            match cstepOp M G op t T with
            | none => leaf acc
            | some (t', T') =>
              let calcs := match op with
                | .alu64Reg .mov _ _ => false
                | .alu64Imm _ x _ | .alu64Reg _ x _ | .alu32Imm _ x _ | .alu32Reg _ x _ | .endian _ x => T'.reg x
                | .callImm _ | .callReg _ | .callSyscall _ | .exit => true
                | _ => false
              .ok (.one ⟨⟨t', T'⟩, y.inv || invokes op, last⟩, if calcs then { acc with starts := acc.starts.set t'.pc } else acc)
      match acc.H[pc]? with
      | some (n, m) =>
        match glue c allow M φ B acc.pen.R n m ⟨t, T⟩ with
        | some z => .ok (.one ⟨z, y.inv, last⟩, acc)
        | none => plain { acc with clash := acc.clash.push pc }
      | none =>
        if hot && acc.starts.test pc && !acc.path.test pc && !acc.bad.test pc then
          match acc with
          | { pen, H, bad, own, taken, dead, kept, cold, coldT, cuts, path, starts, heads, headsI, budget, forksLeft, seeds, ends, clash, forks, joins, saved, targets, notes } =>
            let (pen, H, r, s, why) := tryPhase c allow M φ B ⟨t, T⟩ pen H least
            match r with
            | some z => .ok (.one ⟨z, y.inv, last⟩, { pen, H, bad, own, taken, dead, kept, cold, coldT, cuts, path, starts := starts.set z.t.pc, heads, headsI, budget, forksLeft, seeds, ends, clash, forks, joins, saved := saved + s, targets, notes })
            | none => plain { pen, H, bad := bad.set pc, own, taken, dead, kept, cold, coldT, cuts, path, starts, heads, headsI, budget, forksLeft, seeds, ends, clash, forks, joins, saved, targets, notes := if s ≥ 100 then notes.push s!"{φ.at pc}:{s} {why}" else notes }
        else plain acc

structure PhasePlan where
  R     : PackedIrProg
  C     : PhCert
  L     : BitSet
  start : VmState
  acc   : PlanAcc
  /-- Slots stubs may still use. -/
  free  : BitSet
  /-- Slots at which the residual gives up. -/
  gone  : BitSet
  log   : Array String
  ok    : Bool

def both (a b : BitSet) (n : Nat) : BitSet := n.fold (fun i _ s => if b.test i then s.set i else s) a

/-- Plan in rounds: what clashed in one round is not tried in the next, and paths that lead nowhere bail out where they left the template's run. -/
def planPhases (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (K0 : Copies) (start : VmState) (T0 : Marks) (rounds least : Nat) : Option PhasePlan := Id.run do
  let B := openBase P
  let mut G := K0.G
  let mut φ := K0.φ
  let mut free := K0.free
  -- the slot a cut branch gives up at
  let mut cuts : Std.HashMap Nat Nat := {}
  let n := G.numSlots
  let none' := BitSet.empty n
  let mut bad := none'
  let mut cold := none'
  let mut coldT := none'
  let mut never := none'
  let mut kept := none'
  let mut seeds : Array Nat := #[]
  let mut log := #[s!"copies {K0.insts.size}, slots {P.numSlots} -> {n}, own steps {K0.way.size}, in copies {K0.way.foldl (fun k p => if p ≥ P.numSlots then k + 1 else k) 0}"]
  let mut last : Option PhasePlan := none
  let taken := addressTaken P env.template.mem.rodata
  for i in [0:rounds] do
    let a0 : PlanAcc :=
      { pen := { R := G, free, used := none', pos := 0 }, bad, own := K0.own, taken := K0.taken, dead := K0.dead, kept, cold, coldT, cuts, path := none', starts := none'.set start.pc
        heads := Heads.start G, headsI := Heads.start G, budget := env.maxSteps, forksLeft := env.maxForks }
    match JoinExplore.explore { phMachine G (planStep c allow M φ B G least) (fun _ => ()) with joined := fun a => { a with joins := a.joins + 1 } } prefixPolicy (prefixFuel env.maxSteps) ⟨⟨start, T0⟩, false, []⟩ a0 with
    | .error _ => return last
    | .ok acc =>
      let able (e : Nat) : Bool := if e % 2 == 1 then !never.test (e / 2) else !never.test (e / 2 - 1)
      let new := acc.ends.foldl (fun (a : Array Nat) (e : Nat × Bool × List Nat) =>
        if e.2.1 || K0.dead.test e.1 then a else (((if i < 3 then e.2.2.take 1 else e.2.2).filter able).foldl (fun a e => if a.contains e then a else a.push e) a)) #[]
      let stuck := acc.ends.filter fun (p, inv, l) => inv || K0.dead.test p || !l.any able || i + 3 > rounds
      let new := if i + 3 > rounds then #[] else new
      let kinds := stuck.foldl (fun (a : Array (Nat × Bool)) (e : Nat × Bool × List Nat) => let p := K0.φ.at e.1; if a.contains (p, e.2.1) then a else a.push (p, e.2.1)) #[]
      log := log.push s!"round {i}: steps {env.maxSteps - acc.budget} forks {acc.forks} joins {acc.joins} phases {acc.H.size} saved {acc.saved} clashes {(acc.clash.toList.take 3).map K0.φ.at}/{acc.clash.size} ends {acc.ends.size} cold {(new.toList.take 4).map fun e => (K0.φ.at (if e % 2 == 1 then e / 2 else e / 2 - 1), e % 2 == 0)}/{new.size} stuck {stuck.size} at {kinds.toList.take 12}"
      if i == 0 then log := log.push s!"   no phase at {acc.notes.toList.take 14}"
      let L := (if n.fold (fun p _ b => b || (kept.test p && (match G.getSlot p with | .callReg _ => true | _ => false))) false then both (BitSet.empty n) taken P.numSlots else BitSet.empty n)
      let quiet := acc.clash.isEmpty && acc.ends.isEmpty
      -- the bail-outs
      let R := n.fold (fun p _ (R : PackedIrProg) => if cold.test p then R.setSlot p (.callSyscall SYS_BAIL) else R) acc.pen.R
      let R := n.fold (fun p _ (R : PackedIrProg) =>
        match (if coldT.test p then cuts[p]? else none) with
        | none => R
        | some to =>
          let R := R.setSlot to (.callSyscall SYS_BAIL)
          R.setSlot p (redirect p to (R.getSlot p))) R
      last := some ⟨{ R with leaders := acc.targets.foldl BitSet.set L }, ⟨G, φ, kept, acc.H⟩, L, start, acc, free, cuts.fold (init := cold) (fun s p to => if coldT.test p then s.set to else s), log, quiet⟩
      if quiet then return last
      bad := acc.bad
      for pc in acc.clash do bad := bad.set pc; if cold.test pc then never := never.set pc
      -- a cut branch met after an invocation is whole again
      let hit := acc.clash
      for (p, to) in cuts do if hit.contains to then never := never.set p
      if new.isEmpty then
        for k in [0:acc.ends.size] do
          if stuck.contains acc.ends[k]! then seeds := seeds ++ acc.seeds[k]!
        for _ in [0:4] do
          let S0 := closureLoop M.stops G (2 * n + seeds.size + 1) seeds none'
          let indirect (S : BitSet) (G : PackedIrProg) : Bool := n.fold (fun p _ b => b || (S.test p && (match G.getSlot p with | .callReg _ => true | _ => false))) false
          let G1 := G
          let more := if indirect S0 G then P.numSlots.fold (fun x _ a => if taken.test x then a.push x else a) seeds else seeds
          kept := if indirect S0 G then closureLoop M.stops G1 (3 * n + more.size + 1) more none' else S0
          -- an indirect call that is kept may go anywhere, so it stays one
          let S := kept
          let wrong := n.fold (fun p _ (a : Array Nat) => if p ≥ P.numSlots && S.test p then (match G1.getSlot p, P.getSlot (K0.φ.at p) with | .callImm _, .callReg _ => a.push p | _, _ => a) else a) #[]
          if wrong.isEmpty then break
          for p in wrong do G := G.setSlot p (P.getSlot (K0.φ.at p))
        bad := both bad kept n
      let G' := G
      for e in new do
        if e % 2 == 1 then cold := cold.set (e / 2)
        else
          let p := e / 2 - 1
          if cuts.contains p then coldT := coldT.set p; cold := cold.set (cuts.getD p 0)
          else
            -- a free slot within reach of the branch, from the end of the room behind the copy
            let hi := match K0.insts.findIdx? fun x => x.at' ≤ p && p < x.at' + (x.hi - x.lo) with
              | some j => if j + 1 < K0.insts.size then K0.insts[j + 1]!.at' else n
              | none => 0
            let hi := min hi (p + 32000)
            let f := free
            match (List.range 4000).find? fun k => k + 1 < hi && f.test (hi - 1 - k) with
            | none => never := never.set p
            | some k =>
              let to := hi - 1 - k
              let target := match condOff (G'.getSlot p) with | some o => jumpTargetPc (φ.at p) o | none => 0
              free := free.clear to
              φ := { φ with tab := φ.tab.set! (to - φ.n) target }
              cuts := cuts.insert p to
              coldT := coldT.set p
              cold := cold.set to
      cold := n.fold (fun p _ s => if cold.test p && !kept.test p && !never.test p then s.set p else s) none'
      coldT := n.fold (fun p _ s => if coldT.test p && !kept.test p && !never.test p then s.set p else s) none'
  return last.map fun p => { p with log := log }

end Trjitt.Ir.SlotSpec
