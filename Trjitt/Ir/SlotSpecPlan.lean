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

/-- Extra conditions for a step of the marked evaluator to be skippable.
Keep these separate so the own run can use the very same evaluator result for
the scan, the next marks and the record of refused steps. -/
private def scanAllows (c : SyscallCfg) (allow : UInt32 → Bool) (B : PackedIrProg)
    (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  match op with
  | .callSyscall h =>
    if !allow h || isCpiHash h || stopsRun h then false
    else if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE then !(T.reg 1 || T.reg 2 || T.reg 3)
    else if h == SYS_SOL_MEMSET then !(T.reg 1 || T.reg 3)
    else if h == SYS_SOL_LOG then
      !T.reg 1 && !T.reg 2 && (readKnown c.vm t.mem T (t.getReg 1) (t.getReg 2)).isSome
    else if h == SYS_SOL_MEMCMP then
      !(T.reg 1 || T.reg 2 || T.reg 3 || T.reg 4) &&
        (readKnown c.vm t.mem T (t.getReg 1) (t.getReg 3)).isSome &&
        (readKnown c.vm t.mem T (t.getReg 2) (t.getReg 3)).isSome
    else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS || h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
      !T.reg 4 && (pdaKnown c.vm { t with pc := t.pc + 1 } T (if h == SYS_SOL_CREATE_PROGRAM_ADDRESS then 16 else 15)).isSome
    else isTypedGetter h
  | _ => t.pc < B.numSlots && !mayStop T op

/-- A step of the scan: what `skipStep` allows, as far as the marks tell. -/
def scanStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B : PackedIrProg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  let op := B.getSlot t.pc
  if scanAllows c allow B op t T then cstepOp M B op t T else none

/-- Steps from `t` until something depends on a per-call value or the function returns; the last place at the call depth `d` of the start. -/
def reach (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B : PackedIrProg) (d : Nat) : Nat → Nat → VmState → Marks → Array Nat → Array Nat
  | 0, _, _, _, out => out
  | n + 1, i, t, T, out =>
    let op := B.getSlot t.pc
    if t.frames.size == d && (match op with | .exit => true | _ => false) then out else
    if !scanAllows c allow B op t T then out else
    match cstepOp M B op t T with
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
  let mut next := 0
  while next < n do
    let i := next
    let chunk := min 8 (n - i)
    next := i + chunk
    if chunk == 8 && readU64LE k0 i == 0 && readU64LE k1 i == 0 && readU64LE d0 i == readU64LE d1 i then continue
    let ks := (Array.range chunk).map fun j => kind (i + j)
    if !ks.any fun k => k == 1 || k == 2 then continue
    let val (j w : Nat) : UInt64 := (List.range w).foldl (init := 0) fun v b => v ||| (((known (i + j + b)).getD 0).toUInt64 <<< (8 * b).toUInt64)
    let a := addrOf cfg m1 rid i
    if chunk == 8 && ks.all (· < 2) then
      let v := val 0 8
      if sext32To64 (Int32.ofUInt32 v.toUInt32) == v then out := out.push (.imm .b8 a v)
      else
        if ks.any (· == 1) (stop := 4) then out := out.push (.imm .b4 a (v &&& 0xffffffff))
        if ks.any (· == 1) (start := 4) then out := out.push (.imm .b4 (a + 4) (v >>> 32))
    else
      let mut j := 0
      while j < chunk do
        if ks[j]! == 1 then
          let mut w := 1
          for x in [4, 2] do
            if w == 1 && j + x ≤ chunk && j % x == 0 && (List.range x).all fun b => ks[j + b]! < 2 then w := x
          out := out.push (.imm (widthOf w) (a + j.toUInt64) (val j w)); j := j + w
        else j := j + 1
      if ks.any (· == 2) then
        -- copies: runs of sources that follow each other, from any byte on
        j := if i < done then done - i else 0
        while j < chunk do
          if ks[j]! == 2 then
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

/-- Search for two adjacent unused slots. Skip a whole byte of the
bitmaps at a time over copied code and over previously written stubs. -/
private def seekStub (p : Pen) (count start : Nat) : Option Nat := Id.run do
  let capacity := min p.R.numSlots (min p.free.numBits p.used.numBits)
  let stop := min (start + count) (capacity - 1)
  let mut i := start
  while i < stop do
    let b := i / 8
    if (p.free.bytes.get! b &&& ~~~p.used.bytes.get! b) == 0 then i := 8 * (b + 1)
    else if p.good i then return some i
    else i := i + 1
  return none

/-- Jump from the pen to `to`, in hops if it is far. -/
def hops : Nat → Pen → Nat → Option Pen
  | 0, _, _ => none
  | n + 1, p, to =>
    match p.jump to with
    | some q => some q
    | none =>
      let mid := if to > p.pos then p.pos + 16000 else p.pos - 31000
      (seekStub p 16000 mid).bind fun q => (p.jump q).bind fun p => hops n { p with pos := q } to

/-- How many jumps `hops` takes from `pos`. -/
def hopLen (p : Pen) (to : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, pos =>
    let off : Int := (to : Int) - (pos + 1)
    if -32768 ≤ off && off < 32768 then some 1
    else (seekStub p 16000 (if to > pos then pos + 16000 else pos - 31000)).bind fun q => (hopLen p to n q).map (· + 1)

/-- No-ops of one unit until the stub that began at the count `n0` has taken `k` units, the way to `to` included. -/
def pay (to k n0 : Nat) : Nat → Pen → Option Pen
  | 0, _ => none
  | n + 1, p =>
    let spent := p.n - n0 + 1
    -- At most seven jumps can be left. Away from the end and from a
    -- possible landing gap, the next instruction is a nop regardless of
    -- the distance back. Do not search the same 16000 slots at every nop.
    if spent + 7 < k && spent % 12000 + 7 < 11999 then
      (p.write (.nop 1)).bind (pay to k n0 n)
    else match hopLen p to 7 p.pos with
    | none => none
    | some h =>
      let used := spent + h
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
  let at' ← seekStub p 32500 (pc + 1)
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
  /-- Bytes written before the first stop, for estimating reentry code. -/
  writes : Nat := 0
  stopped : Bool := false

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
      -- The concrete host chooses the path, including forks and invocations.
      -- On a fork cstepOp would refuse the marked branch and the marks stay put.
      let fork := (forkOff T op).isSome
      let step := if fork then none else cstepOp M B op s T
      let easy := step.isSome && !comp && scanAllows c allow B op s T
      let dead := !fork && step.isNone
      let T' := match step with
        | some (_, T') => T'
        | none =>
          match op with
          | .stx w r _ f | .stImm w r f _ => markRange T s.mem (s.getReg r + sextInt64 f.toInt) w.bytes
          | .callSyscall _ => (markRange T s.mem (s.getReg 1) (s.getReg 3)).setReg 0 true
          | .callImm _ | .callReg _ => T.call
          | _ => T
      let writes := if o.stopped || !easy then o.writes else o.writes + match op with
        | .stx w .. | .stImm w .. => w.bytes.toNat
        | .callSyscall h =>
          if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET then (s.getReg 3).toNat
          else if h == SYS_SOL_MEMCMP then 4 else 0
        | _ => 0
      let cost := match op with
        | .callSyscall h => if isCpiHash h then 1 else (s.cu - v.cu).toInt.toNat
        | _ => 1
      ownRun host c allow M B n v T' {
        writes, stopped := o.stopped || !easy, pcs := o.pcs.push s.pc, depth := o.depth.push d
        stop := o.stop.push (!easy), taken := o.taken.push (v.pc != s.pc + 1)
        dead := o.dead.push dead, cost := o.cost.push cost }
    | _ => { o with pcs := o.pcs.push s.pc, depth := o.depth.push d, stop := o.stop.push false, taken := o.taken.push false, dead := o.dead.push false, cost := o.cost.push 1 }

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
  let mut keys : Std.HashMap (Nat × Nat) (Option Nat) := {}
  -- the copy a call runs in, or `none'`
  let none' := 0xffffffff
  let mut owner : Array Nat := #[]
  let mut calls : Array (Nat × Nat × Nat × Nat) := #[]
  let mut depth := 0
  -- where a call at step i returns
  let mut ret := Array.replicate len len
  let mut open_ : Array Nat := #[]
  for i in [0:len] do
    let d := o.depth[i]!
    while open_.size > d do ret := ret.set! open_.back! i; open_ := open_.pop
    if i + 1 < len && o.depth[i + 1]! > d then open_ := open_.push i
  let root := o.pcs[0]!
  let (lo, hi) := extent P root
  let mut extents : Std.HashMap Nat (Nat × Nat) := ({} : Std.HashMap Nat (Nat × Nat)).insert root (lo, hi)
  let mut insts : Array Inst := #[{ lo, hi, at' := 0 }]
  let mut size := hi - lo
  -- Each frame carries the copy paying for it, even under an uncopied call.
  let mut stack : Array (Nat × Nat) := #[(0, 0)]
  for i in [0:len] do
    let d := o.depth[i]!
    depth := max depth d
    while stack.size > d + 1 do stack := stack.pop
    let (me, payer) := stack.back!
    owner := owner.push me
    insts := insts.modify payer fun x => { x with work := x.work + o.cost[i]! }
    if i + 1 < len && o.depth[i + 1]! > d then
      let site := o.pcs[i]!
      let k := (me, site)
      if me == none' then stack := stack.push (none', payer)
      else match keys[k]? with
      | some (some j) => stack := stack.push (j, j)
      | known =>
        if known.isSome || pre[ret[i]!]! == pre[i]! then stack := stack.push (none', payer)
        else
          let f := o.pcs[i + 1]!
          let (lo, hi) := match extents[f]? with
            | some bounds => bounds
            | none => extent P f
          extents := extents.insert f (lo, hi)
          let sz := hi - lo
          if size + sz > limit || sz > 30000 then
            keys := keys.insert k none
            stack := stack.push (none', payer)
          else
            let j := insts.size
            insts := insts.push { lo, hi, at' := 0 }
            size := size + sz
            keys := keys.insert k (some j)
            stack := stack.push (j, j)
            -- Record the actual target of this invocation, including callx and pc 0.
            calls := calls.push (me, site, j, f)
  -- lay them out, each with room for its stubs behind it
  let mut pos := n
  let mut tab : Array Nat := #[]
  let mut pens : Array (Nat × Nat) := #[]
  for j in [0:insts.size] do
    let x := insts[j]!
    insts := insts.set! j { x with at' := pos }
    let mut branches := 0
    for p in [x.lo:x.hi] do
      tab := tab.push p
      if (condOff (P.getSlot p)).isSome then branches := branches + 1
    -- One slot per unit (pay leaves two holes per 12000), one bail-out per
    -- conditional. Reentry can load ten registers (up to four ops each),
    -- four saved registers and jump/call per frame, and replay memory writes.
    -- This is a planning estimate. No entry can start farther than seek's
    -- window, and writeStub refuses phases above 60000 units.
    let entry := 4 * 10 + 2 + (if j == 0 then 18 * depth + o.writes else 0)
    let room := min (32500 + 60000 + 2 * (60000 / 12000))
      (x.work + 2 * (x.work / 12000) + branches + entry)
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
  for (m, site, j, f) in calls do
    let x := insts[m]!
    let y := insts[j]!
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
  targets : Std.HashSet Nat := {}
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
              | .callReg r => let g := callxTarget B (t.getReg r); if T.reg r then acc else { acc with targets := acc.targets.insert g }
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

/-- The end of the room behind the copy containing `pc`. Copies are in
slot order. A slot outside the copied code is not a cut site. -/
private def Copies.cutLimit (K : Copies) (pc : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := K.insts.size
  while lo < hi do
    let j := (lo + hi) / 2
    let x := K.insts[j]!
    if pc < x.at' then hi := j
    else if x.at' + (x.hi - x.lo) ≤ pc then lo := j + 1
    else return if j + 1 < K.insts.size then K.insts[j + 1]!.at' else K.G.numSlots
  return 0

/-- Keep the same reverse preference and 4000-slot search window without
building a list or testing each occupied slot. -/
private def cutSlot (free : BitSet) (hi : Nat) : Option Nat := Id.run do
  let mut i := min hi free.numBits
  let lo := max 1 (hi - 4000)
  while lo < i do
    i := i - 1
    if free.test i then return some i
    if free.bytes.get! (i / 8) == 0 then i := (i / 8) * 8
  return none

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
      -- Keep exploration order for cuts. Remember stuck indices directly:
      -- seeds and ends are appended together by leaf.
      let mut new := #[]
      let mut seen : Std.HashSet Nat := {}
      let mut stuck := #[]
      let mut kinds := #[]
      let mut shown : Std.HashSet (Nat × Bool) := {}
      for k in [0:acc.ends.size] do
        let (p, inv, l) := acc.ends[k]!
        if i + 3 > rounds || inv || K0.dead.test p || !l.any able then
          stuck := stuck.push k
          if kinds.size < 12 then
            let kind := (K0.φ.at p, inv)
            if !shown.contains kind then
              shown := shown.insert kind
              kinds := kinds.push kind
        else
          for e in (if i < 3 then l.take 1 else l) do
            if able e && !seen.contains e then
              seen := seen.insert e
              new := new.push e
      log := log.push s!"round {i}: steps {env.maxSteps - acc.budget} forks {acc.forks} joins {acc.joins} phases {acc.H.size} saved {acc.saved} clashes {(acc.clash.toList.take 3).map K0.φ.at}/{acc.clash.size} ends {acc.ends.size} cold {(new.toList.take 4).map fun e => (K0.φ.at (if e % 2 == 1 then e / 2 else e / 2 - 1), e % 2 == 0)}/{new.size} stuck {stuck.size} at {kinds.toList}"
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
      last := some ⟨{ R with leaders := acc.targets.fold (init := L) BitSet.set }, ⟨G, φ, kept, acc.H⟩, L, start, acc, free, cuts.fold (init := cold) (fun s p to => if coldT.test p then s.set to else s), log, quiet⟩
      if quiet then return last
      bad := acc.bad
      for pc in acc.clash do bad := bad.set pc; if cold.test pc then never := never.set pc
      -- a cut branch met after an invocation is whole again
      if !cuts.isEmpty && !acc.clash.isEmpty then
        let hit := acc.clash.foldl (fun (s : Std.HashSet Nat) p => s.insert p) {}
        for (p, to) in cuts do if hit.contains to then never := never.set p
      if new.isEmpty then
        for k in stuck do seeds := seeds ++ acc.seeds[k]!
        for _ in [0:4] do
          let S0 := closureLoop M.stops G (2 * n + seeds.size + 1) seeds none'
          let indirect (S : BitSet) (G : PackedIrProg) : Bool := n.fold (fun p _ b => b || (S.test p && (match G.getSlot p with | .callReg _ => true | _ => false))) false
          let G1 := G
          let hasIndirect := indirect S0 G
          let more := if hasIndirect then P.numSlots.fold (fun x _ a => if taken.test x then a.push x else a) seeds else seeds
          kept := if hasIndirect then closureLoop M.stops G1 (3 * n + more.size + 1) more none' else S0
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
            let hi := min (K0.cutLimit p) (p + 32000)
            match cutSlot free hi with
            | none => never := never.set p
            | some to =>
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
