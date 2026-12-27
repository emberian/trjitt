-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.SbpfEncode

/-!
# Code for what comes behind a loop

`keepBehind` runs a program as often as it is told, finds the loop whose rounds differ and that costs most, and the place behind it (`findLoopSandwichCut`), looks what all runs have in common there, and has code synthesized for the
rest of the run (`Lims.entry`). `begun_kind_sound` (`KindKept.lean`) says what that code is worth. All here is advice but for `stopAt`; no proof depends on where a run is cut.

The host runs the program's own image to that place. `stopAt` is the program with a system call there: until it comes there it does what the program does (`stopAt_seg`, `KindLoopSandwich.lean`), so the state in
which it calls is the program's.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Sbpf.Encode SvmSyscalls

/-! ## The program up to a place -/

/-- The number of the call that says that the place is reached. No runtime has it. -/
def STOP : UInt32 := 0x504F5453

/-- The program with that call at `b`. -/
def stopAt (P : VerifiedProgram) (b : Nat) : VerifiedProgram := { P with insns := P.insns.set! b (some (.callSyscall STOP)) }

/-! ## Where to cut -/

/-- Where an instruction can go next in its own function. A call comes back; an exit goes nowhere. -/
def nextPcs (P : VerifiedProgram) (pc : Nat) : List Nat :=
  match P.insns.getD pc none with
  | none | some .exit => []
  | some (.ja off) => [jumpTargetPc pc off]
  | some (.jcc64Imm _ _ off _) | some (.jcc64Reg _ _ _ off) | some (.jcc32Imm _ _ off _) | some (.jcc32Reg _ _ _ off) => [pc + 1, jumpTargetPc pc off]
  | some i => [pc + i.slots]

/-- The loop with this head: what gets to one of `lasts` without passing `head`, by instruction. -/
def loopBody (before : Array (List Nat)) (head : Nat) (lasts : List Nat) : Array Bool :=
  let rec go : Nat → List Nat → Array Bool → Array Bool
    | 0, _, body | _, [], body => body
    | n + 1, pc :: todo, body => if body.getD pc true then go n todo body else go n (before.getD pc [] ++ todo) (body.set! pc true)
  go (4 * before.size + 4) lasts ((Array.replicate before.size false).set! head true)

/-- **Where to cut a program in three**: the head of a loop, and the place behind it that is reached most often. `counts`: for every run to learn from how often each instruction ran. A loop that goes round
as often in all of them is no reason to cut: a graph writes it out. Of the others it is the one that costs most; if there is none, the one of all loops. This is advice: every cut is right (`loopSandwich_exact`),
and a bad one is only slow. -/
def findLoopSandwichCut (P : VerifiedProgram) (counts : List (Array Nat)) : Option (Nat × Nat) :=
  let total := counts.foldl (fun a c => a.mapIdx fun pc n => n + c.getD pc 0) (Array.replicate P.numSlots 0)
  let ran := fun pc => total.getD pc 0
  let runs := counts.length
  let varies := fun pc => match counts with | [] => false | c :: l => l.any fun d => d.getD pc 0 != c.getD pc 0
  let edges := (List.range P.numSlots).flatMap fun pc => if ran pc = 0 then [] else ((nextPcs P pc).filter fun t => decide (t < P.numSlots) && ran t != 0).map (pc, ·)
  let before := edges.foldl (fun b e => b.modify e.2 (e.1 :: ·)) (Array.replicate P.numSlots ([] : List Nat))
  let lasts := edges.foldl (fun b e => if e.2 ≤ e.1 then b.modify e.2 (e.1 :: ·) else b) (Array.replicate P.numSlots ([] : List Nat))
  let best := (List.range P.numSlots).foldl (init := (none : Option ((Bool × Nat) × Nat × Nat))) fun best head =>
    if (lasts.getD head []).isEmpty || ran head ≤ runs then best else
    let body := loopBody before head (lasts.getD head [])
    let cost := (List.range P.numSlots).foldl (fun n pc => if body.getD pc false then n + ran pc else n) 0
    match edges.filter fun e => body.getD e.1 false && !body.getD e.2 false with
    | [] => best
    | o :: os =>
      let post := os.foldl (fun a e => if ran a < ran e.2 || (ran a == ran e.2 && decide (e.2 < a)) then e.2 else a) o.2
      let better := fun (b : (Bool × Nat) × Nat × Nat) => if b.1.1 == varies head then decide (b.1.2 < cost) else varies head
      if best.all better then some ((varies head, cost), head, post) else best
  best.map (·.2)

/-! ## What runs have in common there -/

/-- Registers that an instruction reads, and those that it writes. -/
def regsOf : Insn → List Nat × List Nat
  | .alu64Imm op d _ | .alu32Imm op d _ => (if op == .mov then [] else [d.toNat], [d.toNat])
  | .alu64Reg op d r | .alu32Reg op d r => (r.toNat :: if op == .mov then [] else [d.toNat], [d.toNat])
  | .endian _ d => ([d.toNat], [d.toNat])
  | .lddw d _ => ([], [d.toNat])
  | .ldx _ d r _ => ([r.toNat], [d.toNat])
  | .stx _ d r _ => ([d.toNat, r.toNat], [])
  | .stImm _ d _ _ => ([d.toNat], [])
  | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ => ([d.toNat], [])
  | .jcc64Reg _ d r _ | .jcc32Reg _ d r _ => ([d.toNat, r.toNat], [])
  | .callSyscall h => ((List.range (builtinArgs h)).map (· + 1), [0])
  | .callReg r => ([r.toNat], [])
  | .ja _ | .callImm _ | .exit => ([], [])

/-- One run up to the place: its state there, the calls into other programs that are still to come, its steps, and how far up the stack it was. How often each instruction ran is added to `count`. -/
structure Come where
  st : VmState
  calls : List Callee
  steps : Nat
  deep : UInt64

/-- One step, with what called programs did. -/
def stepWith (P : VerifiedProgram) (sys : SyscallHandler) (st : VmState) (calls : List Callee) : StepOutcome × List Callee :=
  match P.insns.getD st.pc none, calls with
  | some (.callSyscall h), c :: rest => if invokes.contains h then match c.answer st with
      | some st' => (.cont st', rest)
      | none => (.halt .syscallAbort st, rest) else (stepInsn P sys st, calls)
  | _, _ => (stepInsn P sys st, calls)

def comeTo (P : VerifiedProgram) (sys : SyscallHandler) (b : Nat) : Nat → VmState → List Callee → Nat → UInt64 → Option Come
  | 0, _, _, _, _ => none
  | n + 1, st, calls, k, deep =>
    let deep := max deep (st.getReg 10)
    if st.pc = b && st.frames.isEmpty then some ⟨st, calls, k, deep⟩ else
    match stepWith P sys st calls with
    | (.cont st', calls) => comeTo P sys b n st' calls (k + 1) deep
    | _ => none

/-- How often each instruction runs. -/
def tally (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → List Callee → Array Nat → Array Nat
  | 0, _, _, count => count
  | n + 1, st, calls, count =>
    let count := count.modify st.pc (· + 1)
    match stepWith P sys st calls with
    | (.cont st', calls) => tally P sys n st' calls count
    | _ => count

/-- What the rest of a run uses of the state it begins with: registers that it reads before it writes them, and words of the stack and the heap, in the order it reads them. -/
structure Uses where
  regs : List Nat := []
  over : List Nat := []
  saved : List (List Nat) := []
  words : Array (UInt64 × MemWidth) := #[]
  seen : Std.HashSet (UInt64 × UInt64) := {}
  stored : Std.HashSet UInt64 := {}

def Uses.read (u : Uses) (a : UInt64) (w : MemWidth) : Uses :=
  if a >>> 32 != 2 && a >>> 32 != 3 then u else
  if u.seen.contains (a, w.bytes) || u.stored.contains (a >>> 3) || u.stored.contains ((a + w.bytes - 1) >>> 3) then u else
  { u with words := u.words.push (a, w), seen := u.seen.insert (a, w.bytes) }

def Uses.store (u : Uses) (a n : UInt64) : Uses :=
  if (a >>> 32 != 2 && a >>> 32 != 3) || n == 0 then u else
  { u with stored := (List.range (min 4096 (((a + n - 1) >>> 3) - (a >>> 3)).toNat + 1)).foldl (fun s i => s.insert ((a >>> 3) + i.toUInt64)) u.stored }

def Uses.range (u : Uses) (a n : UInt64) : Uses := (List.range (min 64 (n.toNat / 8))).foldl (fun u i => u.read (a + (8 * i).toUInt64) .b8) u

def Uses.step (u : Uses) (st : VmState) (i : Insn) : Uses :=
  let (rd, wr) := regsOf i
  let u := { u with regs := rd.foldl (fun l r => if u.over.contains r || l.contains r then l else r :: l) u.regs }
  let u := { u with over := wr.foldl (fun l r => if l.contains r then l else r :: l) u.over }
  match i with
  | .ldx w _ r off => u.read (st.getReg r + offV off) w
  | .stx w r _ off | .stImm w r off _ => u.store (st.getReg r + offV off) w.bytes
  -- a function gives `r6` to `r9` back
  | .callImm _ | .callReg _ => { u with saved := u.over :: u.saved }
  | .exit => match u.saved with
    | l :: rest => { u with over := (u.over.filter (· < 6)) ++ l.filter (6 ≤ ·), saved := rest }
    | [] => if u.over.contains 0 || u.regs.contains 0 then u else { u with regs := 0 :: u.regs }
  | .callSyscall h =>
    let part (u : Uses) (f : Uses → UInt64 → UInt64 → Uses) : Part → Uses
      | .fixed r n => f u (st.getReg r) n.toUInt64
      | .upTo r l => f u (st.getReg r) (st.getReg l)
      | .table r l => f u (st.getReg r) (16 * st.getReg l)
      | _ => u
    let u := ((builtinReads h).getD []).foldl (fun u q => part u Uses.range q) u
    let u := if invokes.contains h then
      ((invokeRd (h == 0xd7449092) (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) (st.getReg 5)).looks (st.mem.load .b8 ·)).foldl (fun u x => u.read x.1 .b8) u else u
    ((builtinWrites h).getD []).foldl (fun u q => part u Uses.store q) u
  | _ => u

def useOf (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → List Callee → Uses → Uses
  | 0, _, _, u => u
  | n + 1, st, calls, u =>
    let u := match P.insns.getD st.pc none with | some i => u.step st i | none => u
    match stepWith P sys st calls with
    | (.cont st', calls) => useOf P sys n st' calls u
    | _ => u

/-- What to count on: what was the same in all runs. A number that is no address may be so by chance, if there was one run only. -/
def commonOf (vals : List (Option UInt64)) : Option UInt64 := match vals with
  | [some v] => if v >>> 32 != 0 && v >>> 32 ≤ 4 then some v else none
  | some v :: rest => if rest.all (· == some v) then some v else none
  | _ => none

/-- Words that the test looks at, at most: it is a load and a comparison for each. -/
def wordsMost : Nat := 256

/-- The entry behind the loop. -/
def entryOf (b : Nat) (runs : List (VmState × Uses)) : Midway :=
  let states := runs.map (·.1)
  let read := fun r => runs.any fun q => q.2.regs.contains r
  let words := (runs.head?.map fun q => q.2.words.toList).getD []
  { pc := b
    pins := (Array.range 11).map fun r => if r < 10 && !read r then none else commonOf (states.map fun s => some s.regs[r]!)
    dead := (List.range 10).filter fun r => !read r
    words := (words.filterMap fun q => (commonOf (states.map fun s => s.mem.load q.2 q.1)).map fun v => (q.1, q.2, v)).take wordsMost }

/-! ## Keeping it -/

/-- Code for the rest of a run, and where the run is cut. -/
structure KeptBehind (P : Loaded) (W : Changes) where
  head : Nat
  entry : Midway
  lims : Lims
  begins : lims.entry = some entry
  kind : KeptKind P lims W
  /-- Instructions before the cut, in all runs. -/
  before : Nat

/-- The places of the function that the program begins with. -/
def outer (P : VerifiedProgram) : Array Bool :=
  let rec go : Nat → List Nat → Array Bool → Array Bool
    | 0, _, s | _, [], s => s
    | n + 1, pc :: todo, s => if s.getD pc true then go n todo s else go n (nextPcs P pc ++ todo) (s.set! pc true)
  go (4 * P.numSlots + 4) [P.entryPc] (Array.replicate P.numSlots false)

/-- Lower a post graph with room below it for the stack used on the way. -/
def lowerBehind (P : Loaded) (J : KindJob) (h : Nat) (E : Midway) (base : Lims)
    (seen : Seen) (good : List (Launch × Come)) : Except String (KeptBehind P J.changes) := do
  let L := { base with entry := some E }
  -- whatever ran before has left something on the stack below this
  let deep := good.foldl (fun m q => max m q.2.deep) 0
  let before := good.foldl (fun n q => n + q.2.steps) 0
  let keep (k : Synth P.prog L (runtimeSpec J.changes)) : KeptBehind P J.changes := ⟨h, E, L, rfl, ⟨k, good.length, seen.steps⟩, before⟩
  match synthesize P.prog L (runtimeSpec J.changes) seen true 60000 [(0x200000000, deep.toNat)] with
  | .ok k => return keep k
  | .error e => match synthesize P.prog L (runtimeSpec J.changes) seen false 60000 [(0x200000000, deep.toNat)] with
    | .ok k => return keep k
    | .error e' => throw s!"{e}; with one copy of every function: {e'}"

/-- **Code for what comes behind the loop.** `cut`: its head and the place behind it; without one it is found. -/
def keepBehind (P : Loaded) (J : KindJob) (cut : Option (Nat × Nat) := none) : Except String (KeptBehind P J.changes) := do
  if P.prog.version.manualStackFrameBump then throw "frames that the program moves itself"
  let sysOf (l : Launch) := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := l.sysvars ++ J.sysvars }
  let start (l : Launch) := l.state P.prog J.lims P.ro P.roAt
  let some (h, b) := cut <|> findLoopSandwichCut P.prog (J.runs.toList.map fun l => tally P.prog (sysOf l) l.units.toNat (start l) l.calls (Array.replicate P.prog.numSlots 0)) | throw "no loop"
  let some i := P.prog.insns.getD b none | throw "no instruction behind the loop"
  if i.slots != 1 then throw "a long instruction behind the loop"
  -- the host can only stop where no caller waits
  let own := outer P.prog
  unless own.getD b false do throw "the loop is in a function that is called"
  if (List.range P.prog.numSlots).any fun pc => match P.prog.insns.getD pc none with | some (.callImm t) => own.getD t false | _ => false then throw "the program calls its own start"
  let comes := J.runs.toList.filterMap fun l => (comeTo P.prog (sysOf l) b l.units.toNat (start l) l.calls 0 0).map (l, ·)
  let (seen, good) := comes.foldl (init := (Seen.new P.prog, [])) fun (s, good) (l, c) =>
    match trace P.prog (sysOf l) l.units.toNat c.st s c.calls with
    | (s', .halt .ok _) => (s', (l, c) :: good)
    | _ => (s, good)
  if good.isEmpty then throw "no run comes behind the loop and ends well"
  let E := entryOf b (good.reverse.map fun (l, c) => (c.st, useOf P.prog (sysOf l) l.units.toNat c.st c.calls {}))
  lowerBehind P J h E (J.known P seen) seen good

/-- A pair of compiled pieces. The prefix hands over at the very head
    selected by `keepBehind`. Its facts belong to the start, not the post. -/
structure KeptSandwich (P : Loaded) (W : Changes) where
  post : KeptBehind P W
  lims : Lims
  cut : HandoverCut
  head : cut.pc = post.head
  stack : cut.stackOk lims = true
  pre : SynthCut P.prog lims cut (runtimeSpec W)

/-- Compile the prefix for a settlement graph's loop head. -/
def keepBefore (P : Loaded) (J : KindJob) (post : KeptBehind P J.changes)
    (hoBase : UInt64) (frames : List (Nat × UInt64)) :
    Except String (KeptSandwich P J.changes) := do
  let cut : HandoverCut := ⟨post.head, hoBase, frames⟩
  let seen := J.runs.foldl (init := Seen.new P.prog) fun s l =>
    let sys := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := l.sysvars ++ J.sysvars }
    let (next, result) := trace P.prog sys l.units.toNat (l.state P.prog J.lims P.ro P.roAt) s l.calls
    match result with
    | .halt .ok _ => next
    | _ => s
  let L := { J.known P seen with entry := none, cut := some cut }
  if hs : cut.stackOk L = true then
    let pre ← match synthesizeCut P.prog L cut (runtimeSpec J.changes) seen true with
      | .ok k => pure k
      | .error _ => synthesizeCut P.prog L cut (runtimeSpec J.changes) seen false
    return ⟨post, L, cut, rfl, hs, pre⟩
  else throw "no room for handover on the stack"

/-- Compile both sides of the chosen loop. As for the existing stop-call
    path, the default is a loop in the outer function. A deeper cut can
    supply the caller descriptors and the first unused stack address. -/
def keepSandwich (P : Loaded) (J : KindJob) (points : Option (Nat × Nat) := none)
    (hoBase : UInt64 := 0x200001000) (frames : List (Nat × UInt64) := []) :
    Except String (KeptSandwich P J.changes) := do
  let post ← keepBehind P J points
  keepBefore P J post hoBase frames

/-- A text with the call at `b`. -/
def stopText (ver : Version) (text : ByteArray) (b : Nat) : ByteArray :=
  pushRawWord (text.extract 0 (8 * b)) (encodeInsnRaw ver b (.callSyscall STOP)).1 ++ text.extract (8 * b + 8) text.size

/-- 1; the head of the loop and the place behind it; the register for the units; the size of the text; how many words the test has; instructions before and behind the cut, in all runs; the program's entry, its version and
the address of its text; for each of the 11 registers what
it has to be and whether it has to; for each word its address, its width and its value; the text up to the place, and the program's own; `KeptKind.words`. -/
def KeptBehind.bytes {P : Loaded} {W : Changes} (k : KeptBehind P W) (text : ByteArray) : ByteArray :=
  let E := k.entry
  let pin (r : Nat) : List UInt64 := match E.pins.getD r none with | some v => [v, 1] | none => [0, 0]
  let ws := E.words.flatMap fun w => [w.1, w.2.1.bytes, w.2.2]
  ([1, k.head.toUInt64, E.pc.toUInt64, E.spare.toUInt64, text.size.toUInt64, E.words.length.toUInt64, k.before.toUInt64, k.kind.steps.toUInt64,
    P.prog.entryPc.toUInt64, (match P.prog.version with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3), P.prog.cfg.textVaddr] ++ (List.range 11).flatMap pin ++ ws).foldl pushW .empty ++
    stopText P.prog.version text E.pc ++ text ++ k.kind.words

/-- `KeptBehind.bytes`, or 0 and why there is none. `post`: where to cut (0: find it), `head`: the loop's head, which is only told again. -/
@[export trjitt_cabi_keep_behind_code]
def keepBehindCAbi (code ro : ByteArray) (entryPc : UInt64) (sbpfVer : UInt32) (textVaddr roAt : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs job : ByteArray) (head post : UInt64) : ByteArray :=
  let r : Except String ByteArray := do
    let P ← loadCodeWithRegistries code ro entryPc sbpfVer textVaddr roAt maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs
    let (J, _) ← rdJob.run { w := job }
    let k ← keepBehind P J (if post == 0 then none else some (head.toNat, post.toNat))
    return k.bytes (Trjitt.LegacyRegistry.resolveLegacyCalls P.prog.version syscallKeys funcKeysAndPcs code)
  match r with
  | .ok b => b
  | .error e => pushW .empty 0 ++ e.toUTF8

/-- The same for a program in its file. -/
@[export trjitt_cabi_keep_behind]
def keepBehindElfCAbi (elf job : ByteArray) (head post : UInt64) : ByteArray :=
  let r : Except String ByteArray := do
    let P ← loadElf elf
    let rel ← Trjitt.ElfReloc.loadRelocatedElf elf
    let (J, _) ← rdJob.run { w := job }
    return (← keepBehind P J (if post == 0 then none else some (head.toNat, post.toNat))).bytes rel.text
  match r with
  | .ok b => b
  | .error e => pushW .empty 0 ++ e.toUTF8

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.keepBehind
#trjitt_verify_axioms Trjitt.Decompile.Kind.keepSandwich
