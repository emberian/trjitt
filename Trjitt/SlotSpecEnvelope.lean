import Trjitt.Analysis.Driver
import Trjitt.Ir.SlotSpecialize

/-!
# Recorded call envelopes for the per-slot partial evaluator

An envelope file holds calls of one program that a validator executed in one slot, with the same
instruction, accounts and input layout:

    "SENV0001" | regs[11] | stack_size | heap_size | mask | cpi_mask
    | n_sysvars x (id, data) | n_calls x call
    call = input | final_input | cu | cu_left | r0 | status
         | n_events x (hash, r1..r5, cu_before, cu_after, r0, failed, n_edits x (address, bytes))

Integers are little-endian `u64`; every byte string is preceded by its length. `mask` marks the input
bytes that vary between calls, `cpi_mask` the bytes a cross-program invocation may write.
`scripts/slot-spec-envelopes/mkenv.py` writes these files from a recorded block.

`Envelope.handler` answers a call's invocations and return-data reads from the recording and every
other system call with `slotHandler`, so a replay that reproduces the recorded outcome also checks
the reference handler against the validator.
-/

namespace Trjitt.SlotSpecEnvelope

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Ir Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize Trjitt.Backend

structure Event where
  hash   : UInt32
  before : UInt64
  after  : UInt64
  r0     : UInt64
  failed : Bool
  edits  : Array (UInt64 × ByteArray)
  deriving Inhabited

structure Call where
  input  : ByteArray
  final  : ByteArray
  cu     : UInt64
  left   : UInt64
  r0     : UInt64
  status : UInt64
  events : Array Event
  deriving Inhabited

structure Envelope where
  regs    : Array UInt64
  stack   : Nat
  heap    : Nat
  mask    : ByteArray
  cpiMask : ByteArray
  sysvars : SysvarTable
  calls   : Array Call

private abbrev Get := StateT Nat (Except String)

private def word (b : ByteArray) : Get UInt64 := do
  let o ← get
  if o + 8 > b.size then throw "truncated envelope"
  set (o + 8)
  return readU64LE b o

private def blob (b : ByteArray) : Get ByteArray := do
  let n := (← word b).toNat
  let o ← get
  if o + n > b.size then throw "truncated envelope"
  set (o + n)
  return b.extract o (o + n)

private def many {α : Type} (b : ByteArray) (f : Get α) : Get (Array α) := do
  let n := (← word b).toNat
  let mut out := #[]
  for _ in [0:n] do out := out.push (← f)
  return out

private def event (b : ByteArray) : Get Event := do
  let hash ← word b
  for _ in [0:5] do discard <| word b
  let before ← word b
  let after ← word b
  let r0 ← word b
  let failed ← word b
  let edits ← many b do return (← word b, ← blob b)
  return { hash := hash.toUInt32, before, after, r0, failed := failed != 0, edits }

private def call (b : ByteArray) : Get Call := do
  let input ← blob b
  let final ← blob b
  let cu ← word b
  let left ← word b
  let r0 ← word b
  let status ← word b
  return { input, final, cu, left, r0, status, events := ← many b (event b) }

def parse (b : ByteArray) : Except String Envelope := do
  if b.extract 0 8 != "SENV0001".toUTF8 then throw "bad envelope magic"
  let go : Get Envelope := do
    let mut regs := #[]
    for _ in [0:11] do regs := regs.push (← word b)
    let stack ← word b
    let heap ← word b
    let mask ← blob b
    let cpiMask ← blob b
    let sysvars ← many b do return (← blob b, ← blob b)
    return { regs, stack := stack.toNat, heap := heap.toNat, mask, cpiMask, sysvars := sysvars.toList,
             calls := ← many b (call b) }
  let (e, _) ← go.run 8
  return e

/-- Entry state of a call. -/
def Envelope.state (e : Envelope) (l : Analysis.Loaded) (c : Call) : VmState :=
  { (Analysis.mkEntryShape l e.regs e.stack e.heap c.input e.mask).tmpl with cu := Int64.ofUInt64 c.cu }

def Envelope.cfg (e : Envelope) (l : Analysis.Loaded) : SyscallCfg :=
  { SyscallCfg.ofProgram l.prog with sysvars := e.sysvars }

def Envelope.env (e : Envelope) (l : Analysis.Loaded) (steps forks : Nat) : SlotEnv :=
  { template := e.state l e.calls[0]!
    marks := (Analysis.mkEntryShape l e.regs e.stack e.heap e.mask e.mask).marks
    maxSteps := steps, maxForks := forks }

private def poke (r : MemRegion) (a : UInt64) (d : ByteArray) : MemRegion :=
  { r with data := d.copySlice 0 r.data (a - r.vaddr).toNat d.size }

private def edit (m : GuestMem) (a : UInt64) (d : ByteArray) : GuestMem :=
  if a ≥ m.input.vaddr then { m with input := poke m.input a d }
  else if a ≥ m.heap.vaddr then { m with heap := poke m.heap a d }
  else { m with stack := poke m.stack a d }

/-- The recorded effect of an invocation lies inside `CpiFrame`: it writes input bytes `cpiMask` marks and
    data lengths of the account records passed, and returns 0. -/
def Envelope.framed (e : Envelope) (l : Analysis.Loaded) (h : UInt32) (s : VmState) (ev : Event) : Bool :=
  match cpiLens (e.cfg l).vm h s with
  | none => false
  | some lens => (ev.failed || ev.r0 == 0) && ev.edits.all fun (a, d) =>
      d.size.all fun k _ =>
        let v := a + k.toUInt64
        (v ≥ s.mem.input.vaddr && e.cpiMask.get! (v - s.mem.input.vaddr).toNat != 0) ||
          lens.any fun w => v ≥ w && v - w < 8

/-- The handler of one recorded call. An invocation that breaks `CpiFrame` stops the program, so the
    replay then fails to reproduce the recording. -/
def Envelope.handler (e : Envelope) (l : Analysis.Loaded) (c : Call) : SyscallHandler := fun h s =>
  if isCpiHash h || h == SYS_SOL_GET_RETURN_DATA then
    match c.events.find? fun ev => ev.hash == h && ev.before == s.cu.toUInt64 with
    | none => .halt .syscallAbort s
    | some ev =>
      let framed := !isCpiHash h || e.framed l h s ev
      let s := { s with cu := Int64.ofUInt64 ev.after, mem := ev.edits.foldl (fun m (a, d) => edit m a d) s.mem }
      if ev.failed || !framed then .halt .syscallAbort s else .cont (s.setReg 0 ev.r0)
  else slotHandler (e.cfg l) h s

/-- Whether an outcome is the recorded one. -/
def Call.matches (c : Call) : StepOutcome → Bool
  | .halt code s => (code == .ok) == (c.status == 0) && s.cu.toUInt64 == c.left &&
      s.getReg 0 == c.r0 && s.mem.input.data == c.final
  | .cont _ => false

/-! ## Report -/

private def count (n : Nat) (f : Nat → Bool) : Nat :=
  n.fold (fun i _ c => if f i then c + 1 else c) 0

private def hex (v : Nat) : String := String.ofList (Nat.toDigits 16 v)

/-- First eight bytes of a program id. -/
private def shortId (b : ByteArray) : String :=
  String.join ((b.toList.take 8).map fun x => (if x < 16 then "0" else "") ++ hex x.toNat)

/-- Where the paths of a prefix end, most frequent first. -/
private def leafKinds (p : PackedIrProg) (leaves : Array Nat) : String := Id.run do
  let mut m : Array (String × Nat) := #[]
  for pc in leaves do
    let k := match p.getSlot pc with
      | .callSyscall h => s!"syscall {hex h.toNat}"
      | .callReg _ => "indirect call"
      | .exit => "exit"
      | .stx .. | .stImm .. | .ldx .. => "memory access"
      | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. => "branch"
      | _ => "budget"
    match m.findIdx? (·.1 == k) with
    | some i => m := m.modify i fun (a, n) => (a, n + 1)
    | none => m := m.push (k, 1)
  return ", ".intercalate ((m.qsort (·.2 > ·.2)).toList.map fun (a, n) => s!"{n} {a}")

/-- Specialize a program for each envelope file and check the residual on every recorded call: one
    line per file. `reach` is what is reachable from the entry, with every function whose address the
    program holds when an indirect call is. Returns the number of files that fail a check. -/
def report (elfPath : String) (files : List String) (steps forks : Nat) : IO UInt32 := do
  let elf ← IO.FS.readBinFile elfPath
  let l ← IO.ofExcept (Analysis.loadProgram elf)
  let rel ← IO.ofExcept (ElfReloc.loadRelocatedElf elf)
  let ir := liftVerifiedProgramWithRaw l.prog rel.text
  let n := ir.numSlots
  let close (seeds : Array Nat) := closureLoop stopsRun ir (4 * n + 2) seeds (BitSet.empty n)
  let taken := addressTaken ir { vaddr := l.roVaddr, data := l.rodata, writable := false }
  let direct := close #[ir.entryPc]
  let reach := if noKeptCallx ir direct then direct else
    close (n.fold (fun x _ a => if taken.test x then a.push x else a) #[ir.entryPc])
  let slot (pc : Nat) : Bool := !(ir.getSlot pc == .empty)
  let cpi (pc : Nat) : Bool := match ir.getSlot pc with | .callSyscall h => isCpiHash h | _ => false
  let g := count n fun pc => reach.test pc && slot pc
  let mut failures : UInt32 := 0
  for f in files do
    let e ← IO.ofExcept (parse (← IO.FS.readBinFile f))
    let t0 ← IO.monoMsNow
    let r := specialize (hostModel (e.cfg l) e.cpiMask) (e.env l steps forks) ir
    let live (pc : Nat) : Bool := r.keep.test pc || r.path.test pc
    let kept := count n fun pc => live pc && slot pc
    let t1 ← IO.monoMsNow
    let mut recorded := 0
    let mut same := 0
    for c in e.calls do
      let run (p : PackedIrProg) := packedSemantics.runFuel p (e.handler l c) 2000000 (e.state l c)
      let a := run ir
      if c.matches a then recorded := recorded + 1
      match a, run r.prog with
      | .halt x s, .halt y t =>
        if x == y && s.pc == t.pc && s.cu == t.cu && (x != .ok || s.getReg 0 == t.getReg 0) &&
            s.mem.input.data == t.mem.input.data && s.mem.stack.data == t.mem.stack.data &&
            s.mem.heap.data == t.mem.heap.data then same := same + 1
      | _, _ => pure ()
    let ok := r.certified && recorded == e.calls.size && same == e.calls.size
    if !ok then failures := failures + 1
    let callees := if r.use.openCpi then "open" else s!"[{", ".intercalate (r.use.callees.toList.map shortId)}]"
    IO.println s!"{(System.FilePath.mk f).fileName.getD f}: {if ok then "ok" else "FAIL"} certified={r.certified} calls={e.calls.size} recorded={recorded} same={same} reach={g} kept={kept} cpiSites={count n fun pc => reach.test pc && cpi pc}->{count n fun pc => live pc && cpi pc} callees={callees} callxFree={r.callxFree} steps={r.steps} forks={r.forks} merges={r.joins} ms={t1 - t0} ends: {leafKinds ir r.leaves}"
  return failures

end Trjitt.SlotSpecEnvelope
