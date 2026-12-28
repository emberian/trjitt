-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindHost
import Trjitt.StepOwned

/-!
# What some runs of a program did

The builder of a merged graph (`KindBuild.lean`) wants to know which way branches went and where addresses pointed. `trace` runs the program on the
reference machine and notes it. These are hints: a graph is checked without them.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- Regions as bits. -/
def regionBit (a : UInt64) : UInt8 := match (a >>> 32) with | 0 => 16 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 8 | _ => 32

/-- What was seen, by instruction. -/
structure Seen where
  /-- 1: reached; 2: a branch taken; 4: not taken; 8: reached from more than one place. -/
  flags : ByteArray
  /-- Where it was reached from first, plus one. -/
  pred : Array Nat
  /-- The regions an access was to (`regionBit`). -/
  area : ByteArray
  /-- The targets of a `callx`, and where an `exit` went back to. -/
  goes : Std.HashMap Nat (Array UInt64)
  count : Array Nat
  /-- The step at which it was reached last. -/
  last : Array Nat
  /-- What a system call was given: for a register, or (from 8 on) an entry of a table, the regions it pointed to and its greatest length. -/
  given : Std.HashMap (Nat × Nat) (UInt8 × UInt64) := {}
  /-- The least and the greatest address on the stack, for the same, and for an access itself (`accessKey`). -/
  onStack : Std.HashMap (Nat × Nat) (UInt64 × UInt64) := {}
  /-- The greatest of these. -/
  deep : UInt64 := 0x200000fff
  /-- The system calls that were made. -/
  calls : List UInt32 := []
  runs : Nat := 0
  /-- Words that the layout of the input depends on and the first bytes of the instruction, by the address of each of their bytes: where the word starts, its width, and
  its value, where all runs had the same. -/
  fixed : Std.HashMap UInt64 (UInt64 × MemWidth × UInt64) := {}
  /-- Words of the input and the accounts that were no longer what the run had started with when they were read: by the instruction, who was waiting (`chainOf`) and the address. -/
  moved : Std.HashMap (Nat × UInt64 × UInt64) Unit := {}
  /-- The memory that this run started on. -/
  origin : Option GuestMem := none
  /-- What comparisons of bytes gave: 1 the same, 2 not. By the instruction and by who was waiting (`chainKey`): a program has one function that makes the call, and
  what its callers compare has nothing in common. -/
  same : Std.HashMap (Nat × UInt64) UInt8 := {}
  /-- How many bytes in the first two were that differed, where a comparison found some and it was always the same number; by the same. -/
  parts : Std.HashMap (Nat × UInt64) (Option Nat) := {}
  /-- How many bytes a call moved or compared, where it was always the same number; by the same. -/
  lens : Std.HashMap (Nat × UInt64) (Option UInt64) := {}
  /-- Which sides of a branch were taken (2 and 4, as in `flags`); by the same. -/
  sides : Std.HashMap (Nat × UInt64) UInt8 := {}
  /-- How often an instruction was reached; by the same. -/
  comes : Std.HashMap (Nat × UInt64) Nat := {}
  /-- How often a call was among its own callers at most, by the instruction behind it. -/
  again : Std.HashMap Nat Nat := {}
  /-- In this run: the step at which an instruction was reached first, and at which a word of eight bytes was read last. -/
  firsts : Std.HashMap Nat Nat := {}
  looks : Std.HashMap UInt64 Nat := {}
  /-- The same of the runs before. -/
  past : List (Std.HashMap Nat Nat × Std.HashMap UInt64 Nat) := []
  /-- Words that the runtime followed for a call into another program, by the call, who was waiting, and their address: the values they had. Below 6: a register. -/
  led : Std.HashMap (Nat × UInt64 × UInt64) (Array UInt64) := {}
  steps : Nat := 0
  deriving Inhabited

/-- The callers that are waiting, innermost first, as one number; 0 stands for all chains. -/
def chainStart : UInt64 := 0xcbf29ce484222325
@[inline] def chainStep (h r : UInt64) : UInt64 := (h ^^^ r) * 0x100000001b3
def chainKey (rets : List UInt64) : UInt64 := (rets.foldl chainStep chainStart) ||| 1

def chainOf (st : VmState) : UInt64 := (st.frames.foldr (fun f h => chainStep h f.returnPc.toUInt64) chainStart) ||| 1

/-- The runs that came to `pc`: the step at which each did, and what it read last when. -/
def Seen.after (s : Seen) (pc : Nat) : List (Nat × Std.HashMap UInt64 Nat) := ((s.firsts, s.looks) :: s.past).filterMap fun (firsts, looks) => (firsts[pc]?).map (·, looks)

/-- Whether one of these runs read from the `n` bytes at `a` after that. What nobody read again is not worth knowing there. -/
def needsIn (runs : List (Nat × Std.HashMap UInt64 Nat)) (a n : UInt64) : Bool :=
  let i := a >>> 3
  let last := (a + n - 1) >>> 3
  runs.any fun (f, looks) => looks[i]?.any (f ≤ ·) || (last != i && looks[last]?.any (f ≤ ·))

def Seen.new (P : VerifiedProgram) : Seen :=
  let z : ByteArray := ⟨Array.replicate (P.numSlots + 1) 0⟩
  { flags := z, pred := Array.replicate (P.numSlots + 1) 0, area := z, goes := {}, count := Array.replicate (P.numSlots + 1) 0, last := Array.replicate (P.numSlots + 1) 0 }

def Seen.has (s : Seen) (pc : Nat) (b : UInt8) : Bool := s.flags.get! pc &&& b != 0

/-- One step, to `dst`. All is changed in one record: whoever keeps the old one makes every step copy arrays as long as the program. -/
def Seen.arrive (s : Seen) (src dst : Nat) : Seen :=
  if dst ≥ s.pred.size then { s with steps := s.steps + 1 } else
  let p := s.pred[dst]!
  let f := s.flags.get! dst ||| 1 ||| (if p != 0 && p != src + 1 then 8 else 0)
  { s with flags := s.flags.set! dst f, pred := if p = 0 then s.pred.set! dst (src + 1) else s.pred, count := s.count.modify dst (· + 1), last := s.last.set! dst (s.steps + 1), firsts := s.firsts.insertIfNew dst (s.steps + 1), steps := s.steps + 1 }

def Seen.goto (s : Seen) (pc : Nat) (a : UInt64) : Seen :=
  let l := s.goes.getD pc #[]
  if l.contains a then s else { s with goes := s.goes.insert pc (l.push a) }

/-- A place on the stack was used. -/
def Seen.touch (s : Seen) (k : Nat × Nat) (a : UInt64) : Seen :=
  if a >>> 32 != 2 then s else
  let s := if a > s.deep then { s with deep := a } else s
  match s.onStack[k]? with
  | some (l, h) => if l ≤ a && a ≤ h then s else { s with onStack := s.onStack.insert k (min l a, max h a) }
  | none => { s with onStack := s.onStack.insert k (a, a) }

def accessKey : Nat := 1000

/-- `n` bytes at `a` are read. -/
def Seen.look (s : Seen) (st : VmState) (a : UInt64) (n : Nat) : Seen :=
  if n = 0 then s else
  let i := a.toNat / 8
  let steps := s.steps
  let words := List.range (min 8192 ((a.toNat + n - 1) / 8 - i + 1))
  let s := { s with looks := words.foldl (fun m k => m.insert (i + k).toUInt64 steps) s.looks }
  if a < 0x400000000 then s else match s.origin with
    | none => s
    | some m =>
      let chain := chainOf st
      words.foldl (init := s) fun s k =>
        let b := (8 * (i + k)).toUInt64
        if st.mem.load .b8 b == m.load .b8 b then s else { s with moved := s.moved.insert (st.pc, chain, b) () }

/-- The words that say where things are in the input (`serialize_parameters`): the number of accounts, for each account the marker of a repeated one with its flags and the
length of its data, the length of the instruction; and the first bytes of the instruction, which say what it is. -/
def layoutWords (m : GuestMem) : List (UInt64 × MemWidth) := Id.run do
  let at_ (o : Nat) : UInt64 := 0x400000000 + o.toUInt64
  let get (o : Nat) : Nat := ((m.load .b8 (at_ o)).getD 0).toNat
  let mut out := [(at_ 0, MemWidth.b8)]
  let mut p := 8
  for _ in List.range (min 256 (get 0)) do
    if (m.load .b1 (at_ p)).getD 0 != 0xff then out := (at_ p, .b1) :: out; p := p + 8
    else out := (at_ (p + 80), .b8) :: (at_ p, .b4) :: out; p := (p + 88 + get (p + 80) + 10240 + 7) / 8 * 8 + 8
  out := (at_ p, .b8) :: out
  return if get p ≥ 8 then (at_ (p + 8), .b8) :: out else if get p ≥ 1 then (at_ (p + 8), .b1) :: out else out

/-- A run starts on this memory. -/
def Seen.start (s : Seen) (m : GuestMem) : Seen :=
  let now := (layoutWords m).foldl (init := ({} : Std.HashMap UInt64 (UInt64 × MemWidth × UInt64))) fun t (a, w) => match m.load w a with
    | some x => (List.range w.bytes.toNat).foldl (fun t i => t.insert (a + i.toUInt64) (a, w, x)) t
    | none => t
  { s with past := (s.firsts, s.looks) :: s.past, firsts := {}, looks := {}, origin := some m, fixed := if s.steps = 0 then now else s.fixed.filter fun a q => now[a]? == some q }

def Seen.give (s : Seen) (pc i : Nat) (a n : UInt64) : Seen :=
  let (r, m) := s.given.getD (pc, i) (0, 0)
  let s := s.touch (pc, i) a
  { s with given := s.given.insert (pc, i) (r ||| regionBit a, max m n) }

/-- A function is called: `nx` is behind the call. -/
def Seen.enter (s : Seen) (st : VmState) (nx : Nat) : Seen :=
  let n := st.frames.foldl (fun n f => if f.returnPc = nx then n + 1 else n) 1
  if n ≤ s.again.getD nx 0 then s else { s with again := s.again.insert nx n }

/-- The memory that a system call is given. -/
def Seen.call (s : Seen) (st : VmState) (h : UInt32) : Seen :=
  ((builtinSpec.reads h).getD [] ++ (builtinSpec.writes h).getD []).foldl (init := s) fun s q => match q with
    | .fixed r _ => s.give st.pc r.toNat (st.getReg r) 0
    | .upTo r l | .table r l => (s.give st.pc r.toNat (st.getReg r) 0).give st.pc l.toNat 0 (st.getReg l)
    | .place .. | .invoke _ => s
    | .slices r l => (List.range (min 64 (st.getReg l).toNat)).foldl (init := s) fun s i =>
        match st.mem.load .b8 (st.getReg r + (16 * i).toUInt64), st.mem.load .b8 (st.getReg r + (16 * i + 8).toUInt64) with
        | some a, some n => s.give st.pc (8 + i) a n
        | _, _ => s

/-- What a system call reads. -/
def Seen.reads (s : Seen) (st : VmState) (h : UInt32) : Seen :=
  ((builtinSpec.reads h).getD []).foldl (init := s) fun s q => match q with
    | .fixed r n => s.look st (st.getReg r) n
    | .upTo r l => s.look st (st.getReg r) (st.getReg l).toNat
    | .table r l => s.look st (st.getReg r) (16 * min 64 (st.getReg l).toNat)
    | .place .. | .invoke _ => s
    | .slices r l => (List.range (min 64 (st.getReg l).toNat)).foldl (init := s) fun s i =>
        match st.mem.load .b8 (st.getReg r + (16 * i).toUInt64), st.mem.load .b8 (st.getReg r + (16 * i + 8).toUInt64) with
        | some a, some n => s.look st a n.toNat
        | _, _ => s

/-- Whether the bytes that are compared are the same. -/
def Seen.compare (s : Seen) (st : VmState) : Seen :=
  let eq := (List.range (st.getReg 3).toNat).all fun i => st.mem.load .b1 (st.getReg 1 + i.toUInt64) == st.mem.load .b1 (st.getReg 2 + i.toUInt64)
  let put (m : Std.HashMap (Nat × UInt64) UInt8) (k : Nat × UInt64) := m.insert k (m.getD k 0 ||| if eq then 1 else 2)
  let s := { s with same := put (put s.same (st.pc, 0)) (st.pc, chainOf st) }
  match (List.range (st.getReg 3).toNat).find? fun i => st.mem.load .b1 (st.getReg 1 + i.toUInt64) != st.mem.load .b1 (st.getReg 2 + i.toUInt64) with
  | none => s
  | some k =>
    let part (m : Std.HashMap (Nat × UInt64) (Option Nat)) (key : Nat × UInt64) := match m[key]? with
      | none => m.insert key (some k)
      | some (some j) => if j = k then m else m.insert key none
      | some none => m
    { s with parts := part (part s.parts (st.pc, 0)) (st.pc, chainOf st) }

/-- The length that a call which moves or compares bytes is given. -/
def Seen.long (s : Seen) (st : VmState) : Seen :=
  let n := st.getReg 3
  let put (m : Std.HashMap (Nat × UInt64) (Option UInt64)) (k : Nat × UInt64) := match m[k]? with
    | none => m.insert k (some n)
    | some (some j) => if j = n then m else m.insert k none
    | some none => m
  { s with lens := put (put s.lens (st.pc, 0)) (st.pc, chainOf st) }

/-- The words that are looked at, and what they hold. -/
def Rd.looks (ld : UInt64 → Option UInt64) : Rd → List (UInt64 × UInt64)
  | .stop => []
  | .take _ _ k => k.looks ld
  | .look a k => match ld a with
    | some v => (a, v) :: (k v).looks ld
    | none => []

/-- A call into another program. -/
def Seen.lead (s : Seen) (st : VmState) (h : UInt32) : Seen :=
  if !invokes.contains h then s else
  let words := (invokeRd (h == 0xd7449092) (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) (st.getReg 5)).looks (st.mem.load .b8 ·)
  let regs := [1, 2, 3, 4, 5].map fun i => (i.toUInt64, st.getReg i.toUInt8)
  let chain := chainOf st
  (regs ++ words).foldl (init := s) fun s (a, v) =>
    let l := s.led.getD (st.pc, chain, a) #[]
    if l.contains v then s else { s with led := s.led.insert (st.pc, chain, a) (l.push v) }

/-- What the instruction at `st.pc` is about to do. -/
def Seen.watch (s : Seen) (P : VerifiedProgram) (st : VmState) : Seen :=
  let pc := st.pc
  let site := (pc, chainOf st)
  let s := { s with comes := s.comes.insert site (s.comes.getD site 0 + 1) }
  let mark (s : Seen) (b : UInt8) : Seen :=
    { s with flags := s.flags.set! pc (s.flags.get! pc ||| b), sides := s.sides.insert site (s.sides.getD site 0 ||| b) }
  let area (s : Seen) (r : Reg) (off : Int16) : Seen :=
    let a := st.getReg r + offV off
    let s := s.touch (pc, accessKey) a
    { s with area := s.area.set! pc (s.area.get! pc ||| regionBit a) }
  match P.insns[pc]! with
  | some (.ldx w _ r off) => (area s r off).look st (st.getReg r + offV off) w.bytes.toNat
  | some (.stx _ r _ off) | some (.stImm _ r off _) => area s r off
  | some (.jcc64Imm c d _ imm) => mark s (if evalJcc64 c (st.getReg d) (sext32To64 imm) then 2 else 4)
  | some (.jcc64Reg c d r _) => mark s (if evalJcc64 c (st.getReg d) (st.getReg r) then 2 else 4)
  | some (.jcc32Imm c d _ imm) => mark s (if evalJcc32 c (st.getReg d) (sext32To64 imm) then 2 else 4)
  | some (.jcc32Reg c d r _) => mark s (if evalJcc32 c (st.getReg d) (st.getReg r) then 2 else 4)
  | some (.callReg r) => (s.goto pc (st.getReg r)).enter st (pc + 1)
  | some (.callImm _) => s.enter st (pc + 1)
  -- the smaller operand of an addition: is it an index?
  | some (.alu64Reg .add d r) => s.give pc 0 0 (min (st.getReg d) (st.getReg r))
  | some (.callSyscall h) => let s := ((s.call st h).reads st h).lead st h; let s := if (builtinDirect h).isSome then s.long st else s; let s := if builtinDirect h == some .compare then s.compare st else s; if s.calls.contains h then s else { s with calls := h :: s.calls }
  | some .exit => if st.frames.size > 0 then s.goto pc st.frames.back!.returnPc.toUInt64 else s
  | _ => s

/-- What a called program did, as a host recorded it: what the call returned, the units that were left, and the bytes it changed. -/
structure Callee where
  r0 : UInt64
  units : UInt64
  patches : List (UInt64 × ByteArray)
  /-- What it left as return data, and which program that was from. -/
  data : ByteArray := .empty
  program : ByteArray := .empty
  deriving Inhabited

/-- Other bytes in the input or in a further region, whether or not the program may write there. -/
def patch (m : GuestMem) (a : UInt64) (b : ByteArray) : Option GuestMem :=
  let put (r : MemRegion) : Option MemRegion := (r.offsetOf a b.size.toUInt64).map fun o => { r with data := b.copySlice 0 r.data o b.size }
  match put m.input with
  | some input => some { m with input }
  | none => (List.range m.extRegions.size).findSome? fun i => (put m.extRegions[i]!).map fun r => { m with extRegions := m.extRegions.set! i r }

/-- The machine behind a call into another program. -/
def Callee.answer (c : Callee) (st : VmState) : Option VmState :=
  let mem := c.patches.foldl (init := some st.mem) fun m (a, b) => m.bind (patch · a b)
  mem.map fun mem => { st.setReg 0 c.r0 with mem, cu := c.units.toInt64, pc := st.pc + 1, returnData := c.data, returnProgramId := c.program }

/-- Follow one run to its end. `calls`: what the programs did that it called, in order. -/
def follow (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Seen → (calls : List Callee := []) → Seen × StepOutcome
  | 0, st, s, _ => (s, .halt .outOfCompute st)
  | n + 1, st, s, calls =>
    if st.pc ≥ P.numSlots then (s, .halt .executionOverrun st) else
    let s := s.watch P st
    let pc := st.pc
    let inner := match P.insns[pc]!, calls with
      | some (.callSyscall h), c :: rest => if invokes.contains h then (c.answer st).map (·, rest) else none
      | _, _ => none
    match inner with
    | some (st', rest) => follow P sys n st' (s.arrive pc st'.pc) rest
    | none => match stepInsn P sys st with
      | .cont st' => follow P sys n st' (s.arrive pc st'.pc) calls
      | .halt c z => ({ s with steps := s.steps + 1, runs := s.runs + 1 }, .halt c z)

/-- What of a fact some run read, word by word: what no run read is not worth comparing. -/
def Seen.read (s : Seen) (f : Nat × ByteArray) : List (Nat × ByteArray) := Id.run do
  let maps := s.looks :: s.past.map (·.2)
  let stop := f.1 + f.2.size
  let mut out := []
  let mut from_ : Option Nat := none
  for w in [f.1 / 8 : (stop + 7) / 8 + 1] do
    let hit := 8 * w < stop && maps.any (·.contains w.toUInt64)
    match from_, hit with
    | none, true => from_ := some (max f.1 (8 * w))
    | some a, false => out := (a, f.2.extract (a - f.1) (min stop (8 * w) - f.1)) :: out; from_ := none
    | _, _ => pure ()
  return out.reverse

/-- One run from its start. -/
def trace (P : VerifiedProgram) (sys : SyscallHandler) (n : Nat) (st : VmState) (s : Seen) (calls : List Callee := []) : Seen × StepOutcome :=
  follow P sys n st (s.start st.mem) calls

/-- How the runtime starts a program: `input` at `0x400000000`, `r2`, the units, and further regions; then what called programs did in the run, and the sysvars as it saw them. -/
structure Launch where
  input : ByteArray
  r2 : UInt64
  units : UInt64
  exts : Array MemRegion := #[]
  calls : List Callee := []
  sysvars : SysvarTable := []
  deriving Inhabited

def Launch.state (l : Launch) (P : VerifiedProgram) (L : Lims) (ro : ByteArray) (roAt : UInt64) : VmState :=
  { regs := #[0, 0x400000000, l.r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := P.entryPc, cu := l.units.toInt64, frames := #[],
    mem := { rodata := ⟨roAt, ro, false⟩, stack := ⟨0x200000000, zeroByteArray L.stack, true⟩, heap := ⟨0x300000000, zeroByteArray L.heap, true⟩, input := ⟨0x400000000, l.input, true⟩, extRegions := l.exts } }

end Trjitt.Decompile.Kind
