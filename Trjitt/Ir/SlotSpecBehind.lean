-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecReentry
import Trjitt.Ir.SlotSpecialize

/-!
# A residual program that starts behind the prefix (`Trjitt.Ir.SlotSpecialize`)

`specializeBehind env P` finds how far every matching call goes the same way (`SlotSpec.skipRun`), specializes `P` for what comes after, and writes a few
instructions into slots the residual does not reach: they load the call's own bytes to where the prefix would have copied them, and make the calls the prefix is
in. The host enters there with the snapshot, and the instructions of the prefix are not run at all, nor its system calls.

Nothing in the search and in the code writer is trusted. `specializeBehind` runs the instructions it wrote on the snapshot and compares
(`SlotSpec.agree`), and `specializeBehind_sound` is about what passes.
-/

namespace Trjitt.Ir.SlotSpecialize

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend Trjitt.Ir.SlotSpec
open Trjitt.Decompile.FissionCert (byteOf)

/-! ## 1. How far (untrusted) -/

/-- What the search for a place to start from remembers: for each stretch of steps at one call depth the depth and the last step, and the first step that computed
with an unknown value. -/
structure Scan where
  parts : Array (Nat × Nat) := #[]
  first : Option Nat := none
  last  : Nat := 0

def computes (op : IrOpView) (b : SlotSpec.Trail) : Bool :=
  match op with
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .endian _ d => b.T.reg d && (b.S.reg d).size == 0
  | _ => false

/-- Follow the template until it cannot go on. -/
def scan (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) : Nat → Nat → SlotSpec.Trail → Scan → Scan
  | 0, i, _, out => { out with last := i }
  | n + 1, i, a, out =>
    let d := a.t.frames.size
    let op := P.getSlot a.t.pc
    let out := { out with parts := if out.parts.back?.any (·.1 == d) then out.parts.pop.push (d, i) else out.parts.push (d, i) }
    match skipStep c allow M P a with
    | none => { out with last := i }
    | some b => scan c allow M P n (i + 1) b (if out.first.isNone && computes op b then { out with first := some i } else out)

/-- Places to try, the farthest first: where the template stops, where it first computes with an unknown value, and before the calls it is in. -/
def Scan.places (s : Scan) : List Nat := Id.run do
  let far := s.last
  let mut out := [far]
  let first := s.first.getD far
  if first < far then out := out ++ [first]
  let mut d := 1000000
  for (e, i) in s.parts.toList.reverse do
    if i < first && e < d then
      if d != 1000000 || i + 1 < first then out := out ++ [i]
      d := e
  return out.filter (· > 0) |>.take 7

/-- Every byte that may differ has a source. -/
def covered (a : SlotSpec.Trail) : Bool := agree a a

/-! ## 2. The code that enters (untrusted) -/

/-- Eight sources of a register as a load: the width and the input byte it starts at. -/
def loadOf (a : Srcs) : Option (MemWidth × Nat) :=
  let run (w : Nat) : Bool := (List.range 8).all fun i => if i < w then a.getD i 0 == a.getD 0 0 + i else a.getD i 0 == 1
  let s := a.getD 0 0
  if s < 257 then none
  else if run 8 then some (.b8, s - 257) else if run 4 then some (.b4, s - 257) else if run 2 then some (.b2, s - 257) else if run 1 then some (.b1, s - 257) else none

/-- `r := v`. -/
def constOps (r : Reg) (v : UInt64) : Array IrOpView :=
  let lo : Int32 := Int32.ofUInt32 v.toUInt32
  if sext32To64 lo == v then #[.alu64Imm .mov r lo]
  else
    let hi : Int32 := Int32.ofUInt32 ((v - sext32To64 lo) >>> 32).toUInt32
    let a := #[.alu64Imm .mov r hi, .alu64Imm .lsh r 32]
    if lo == 0 then a else a.push (.alu64Imm .add r lo)

/-- The word whose bytes are known, or `none` when a byte is not. -/
def wordOf (marked : Bool) (a : Srcs) (v : UInt64) : Option UInt64 :=
  if !marked then some v
  else (List.range 8).foldlM (init := 0) fun w i =>
    let x := a.getD i 0
    if x != 0 && x ≤ 256 then some (w ||| ((x - 1).toUInt64 <<< (8 * i).toUInt64)) else none

/-- Guest address of byte `o` of a region. -/
def addrOf (cfg : AgaveConfig) (m : GuestMem) (rid : MemRegionId) (o : Nat) : UInt64 :=
  let r := getRegion m rid
  match rid with
  | .stack =>
    if cfg.enableStackFrameGaps then
      let f := cfg.stackFrameSize
      r.vaddr + (o / f * (2 * f) + o % f).toUInt64
    else r.vaddr + o.toUInt64
  | _ => r.vaddr + o.toUInt64

/-- `r := ` the register `a` stands for. -/
def regOps (cfg : AgaveConfig) (m : GuestMem) (r : Reg) (marked : Bool) (a : Srcs) (v : UInt64) : Option (Array IrOpView) :=
  match wordOf marked a v with
  | some v => some (constOps r v)
  | none => (loadOf a).map fun (w, o) => (constOps r (addrOf cfg m .input o)).push (.ldx w r r 0)

/-- Copies of input bytes to a region: runs of sources that follow each other, in the widest pieces. `r1` and `r2` hold the last bases. -/
def copyOps (cfg : AgaveConfig) (m : GuestMem) (rid : MemRegionId) (mk : ByteArray) (a : Array Nat) (skip : Nat → Bool) : Array IrOpView := Id.run do
  let n := mk.size
  let mut out := #[]
  let mut i := 0
  let mut bs : Option UInt64 := none
  let mut bd : Option UInt64 := none
  for _ in [0:n] do
    if i ≥ n then break
    let x := a.getD i 0
    if mk.get! i == 0 || x < 257 || skip i then i := i + 1
    else
      let mut l := 1
      while l < 8 && i + l < n && mk.get! (i + l) != 0 && a.getD (i + l) 0 == x + l do l := l + 1
      let (w, k) := if l ≥ 8 then (MemWidth.b8, 8) else if l ≥ 4 then (.b4, 4) else if l ≥ 2 then (.b2, 2) else (.b1, 1)
      let s := addrOf cfg m .input (x - 257)
      let d := addrOf cfg m rid i
      let near (b : Option UInt64) (v : UInt64) : Option Nat := b.bind fun b => if b ≤ v && v - b < 32768 then some (v - b).toNat else none
      let os := (near bs s).getD 0
      let od := (near bd d).getD 0
      if (near bs s).isNone then out := out ++ constOps 1 s; bs := some s
      if (near bd d).isNone then out := out ++ constOps 2 d; bd := some d
      out := (out.push (.ldx w 0 1 (Int16.ofNat os))).push (.stx w 2 0 (Int16.ofNat od))
      i := i + k
  return out

/-- Bytes of the input the prefix has changed to known values. -/
def inputOps (cfg : AgaveConfig) (m : GuestMem) (T0 : ByteArray) (old : ByteArray) (a : SlotSpec.Trail) : Array IrOpView := Id.run do
  let new := a.t.mem.input.data
  let known (i : Nat) : Option UInt8 :=
    if a.T.input.get! i == 0 then some (new.get! i) else let x := a.S.input.getD i 0; if x != 0 && x ≤ 256 then some (x - 1).toUInt8 else none
  let mut out := #[]
  let mut bd : Option UInt64 := none
  for i in [0:new.size] do
    match known i with
    | none => pure ()
    | some v =>
      if T0.get! i != 0 || old.get! i != v then
        let d := addrOf cfg m .input i
        let near := bd.any fun b => b ≤ d && d - b < 32768
        if !near then out := out ++ constOps 2 d; bd := some d
        out := out.push (.stImm .b1 2 (Int16.ofNat ((d - bd.getD 0).toNat)) (Int32.ofNat v.toNat))
  return out

/-- Code being laid out in slots nobody reaches. -/
structure Pen where
  R    : PackedIrProg
  free : BitSet
  used : BitSet
  pos  : Nat
  n    : Nat := 0

namespace Pen

def ok (p : Pen) (i : Nat) : Bool := i < p.R.numSlots && p.free.test i && !p.used.test i
def good (p : Pen) (i : Nat) : Bool := p.ok i && p.ok (i + 1)

def put (p : Pen) (i : Nat) (op : IrOpView) : Pen := { p with R := p.R.setSlot i op, used := p.used.set i, n := p.n + 1 }

/-- The first good slot from `i` on, among `k`. -/
def seek (p : Pen) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if p.good i then some i else seek p k (i + 1)

/-- A jump at the pen to `to`, which leaves the pen nowhere. -/
def jump (p : Pen) (to : Nat) : Option Pen :=
  let off : Int := (to : Int) - (p.pos + 1)
  if -32768 ≤ off ∧ off < 32768 then some (p.put p.pos (.ja (Int16.ofInt off))) else none

/-- One instruction, and the pen behind it. The pen stands at a good slot before and after. -/
def write (p : Pen) (op : IrOpView) : Option Pen :=
  let q := { p.put p.pos op with pos := p.pos + 1 }
  if q.good q.pos then some q
  else (q.seek 30000 (q.pos + 1)).bind fun to => (q.jump to).map fun q => { q with pos := to }

def writes (p : Pen) (ops : Array IrOpView) : Option Pen := ops.foldlM write p

/-- Move to a good slot near `at'`. -/
def start (p : Pen) (at' : Nat) : Option Pen := (p.seek 24000 (at' - 1000)).map fun i => { p with pos := i }

end Pen

/-- The instructions that lead from the snapshot to `a`. Returns the residual, where it is entered and how many instructions that takes. -/
def reentryCode (cfg : AgaveConfig) (R : PackedIrProg) (free : BitSet) (T0 old : ByteArray) (a : SlotSpec.Trail) : Option (Pen × Nat) := do
  let m := a.t.mem
  let site (k : Nat) : Nat := if k < a.t.frames.size then a.t.frames[k]!.returnPc - 1 else a.t.pc
  let p : Pen := { R, free, used := BitSet.empty R.numSlots, pos := 0 }
  -- the call sites are taken first, so that no code is laid over them
  let p := (List.range a.t.frames.size).foldl (fun p k => { p with used := p.used.set (site k) }) p
  if !(List.range a.t.frames.size).all (fun k => free.test (site k)) then none
  let p ← p.start (site 0)
  let entry := p.pos
  let p ← p.writes (copyOps cfg m .stack a.T.stack a.S.stack fun _ => false)
  let p ← p.writes (copyOps cfg m .heap a.T.heap a.S.heap fun _ => false)
  let p ← p.writes (copyOps cfg m .input a.T.input a.S.input fun i => a.S.input.getD i 0 == 257 + i)
  let p ← p.writes (inputOps cfg m T0 old a)
  let mut p := p
  for k in [0:a.t.frames.size] do
    let f := a.t.frames[k]!
    let mk := a.T.fm[k]!
    let s := a.S.fr[k]!
    p ← p.writes (← regOps cfg m 6 mk.m6 s.1 f.savedR6)
    p ← p.writes (← regOps cfg m 7 mk.m7 s.2.1 f.savedR7)
    p ← p.writes (← regOps cfg m 8 mk.m8 s.2.2.1 f.savedR8)
    p ← p.writes (← regOps cfg m 9 mk.m9 s.2.2.2 f.savedR9)
    p ← p.jump (site k)
    let q ← p.start (site (k + 1))
    p := { q.put (site k) (.callImm q.pos.toUInt32) with pos := q.pos }
  for r in [0:10] do
    p ← p.writes (← regOps cfg m r.toUInt8 (a.T.reg r.toUInt8) (a.S.regs.getD r #[]) a.t.regs[r]!)
  p ← p.jump a.t.pc
  return (p, entry)

/-- The snapshot: memory as the prefix leaves it, with known bytes for the marked ones that have one, and the call's input as it began. -/
def snapshotOf (env : SlotEnv) (a : SlotSpec.Trail) (entry : Nat) : VmState :=
  let fix (mk : ByteArray) (s : Array Nat) (r : MemRegion) : MemRegion :=
    { r with data := mk.size.fold (fun i _ d => if mk.get! i != 0 then (let x := s.getD i 0; d.set! i (if x != 0 && x ≤ 256 then (x - 1).toUInt8 else 0)) else d) r.data }
  let r10 := if a.t.frames.size = 0 then a.t.regs[10]! else a.t.frames[0]!.savedR10
  { env.template with
    regs := (Array.replicate 11 0).set! 10 r10, pc := entry, frames := #[]
    mem := { env.template.mem with stack := fix a.T.stack a.S.stack a.t.mem.stack, heap := fix a.T.heap a.S.heap a.t.mem.heap } }

/-! ## 3. The check -/

/-- `P` for the runs before the residual: every slot may be landed on, which changes no result (`DirectEntries.run_eq`). -/
def openBase (P : PackedIrProg) : PackedIrProg := withLandings P (everywhere P.numSlots)

structure Behind where
  ok     : Bool
  /-- What the skipped part costs. A call with a smaller budget runs the ordinary program. -/
  needs  : Nat
  /-- What the host debits: `needs` less the instructions the residual enters with. -/
  debit  : Nat
  /-- Instructions of the template that are skipped, and those run instead. -/
  steps  : Nat
  extra  : Nat
  /-- Registers, pc, stack and heap a call is entered with. -/
  state  : VmState
  /-- Where the template stands behind the prefix. -/
  trail  : SlotSpec.Trail
  spec   : SpecResult
  deriving Inhabited

def memRegionsEq (xs ys : Array MemRegion) : Bool :=
  decide (xs.size = ys.size) &&
  allBelow (fun i =>
    let a := xs[i]!; let b := ys[i]!
    decide (a.vaddr = b.vaddr) && decide (a.writable = b.writable) && decide (a.data = b.data)) xs.size

theorem memRegionsEq_sound {xs ys : Array MemRegion} (h : memRegionsEq xs ys = true) : xs = ys := by
  simp only [memRegionsEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsz, hall⟩ := h
  apply Array.ext hsz
  intro i h1 h2
  have hi := allBelow_spec _ _ hall i h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨hv, hw⟩, hd⟩ := hi
  rw [getElem!_pos xs i h1, getElem!_pos ys i h2] at hv hw hd
  cases hx : xs[i]'h1; cases hy : ys[i]'h2
  rw [hx, hy] at hv hw hd
  simp only at hv hw hd
  subst hv hw hd; rfl

/-- Everything the theorem needs: the prefix ends in `a`, the entry code leads to the same state, and the residual is certified from there on. -/
def certifyBehind (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (F : Finder (asProg P)) (n m : Nat) (a : SlotSpec.Trail) (u : VmState)
    (L : BitSet) (ns : ByteArray) (S : BitSet) (use : SysUse) : Option SlotSpec.Trail :=
  let B : PackedIrProg := { P with entryPc := u.pc }
  let R : PackedIrProg := { withLandings B L with slots := ns }
  if env.template.frames.size = 0 ∧ u.frames.size = 0 ∧ u.regs.size = 11 ∧ memRegionsEq u.mem.extRegions env.template.mem.extRegions = true then
    -- The host replays all skipped messages. The synthetic entry must make no system calls.
    match skipRun c (fun _ => false) M R m ⟨u, env.marks.onlyInput u, .start u env.marks, 0⟩ with
    | none => none
    | some b => if agree a b && decide (b.k ≤ a.k) && certifyAll M B F L ns S use ⟨env.maxSteps, env.maxForks⟩ a.t a.T then some b else none
  else none

/-- One attempt: skip exactly `n` steps. -/
def behindAt (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (F : Finder (asProg P)) (n : Nat) : Option Behind := do
  let a ← skipRun c allow M (openBase P) n ⟨env.template, env.marks, .start env.template env.marks, 0⟩
  if !covered a then none
  let pl ← plan M { env with template := a.t, marks := a.T, rewriteBranches := false } P F
  let free := P.numSlots.fold (fun i _ (f : BitSet) => if !(P.getSlot i == .empty) && !pl.S.test i && !pl.acc.path.test i then f.set i else f) (BitSet.empty P.numSlots)
  let (p, entry) ← reentryCode P.cfg { P with slots := pl.ns } free env.marks.input env.template.mem.input.data a
  if entry == P.entryPc then none
  let callxFree := noKeptCallx P pl.S
  let L := (pl.acc.targets.push entry).foldl BitSet.set (if callxFree then BitSet.empty P.numSlots else addressTaken P env.template.mem.rodata)
  let u := { snapshotOf env a entry with mem := { (snapshotOf env a entry).mem with input := env.template.mem.input, rodata := env.template.mem.rodata, extRegions := env.template.mem.extRegions } }
  let b ← certifyBehind c allow M env P F n p.n a u L p.R.slots pl.S pl.use
  return { ok := true, needs := a.k, debit := a.k - b.k, steps := n, extra := p.n, state := u, trail := a,
           spec := ⟨{ withLandings { P with entryPc := entry } L with slots := p.R.slots }, true, callxFree, pl.use, pl.acc.steps, pl.S, pl.acc.path, pl.acc.forks, pl.acc.joins, pl.acc.leaves⟩ }

/-- The farthest place the residual can start from. `none`: there is none, and `specializeResume` or `specialize` have to do. -/
def specializeBehind (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : Option Behind :=
  let s := scan c allow M (openBase P) env.maxSteps 0 ⟨env.template, env.marks, .start env.template env.marks, 0⟩ {}
  s.places.findSome? (behindAt c allow M env P (Finder.make (asProg P)))

/-- Record one instruction before consuming its trail, shared by both replay paths. -/
def recordSkippedCall (c : SyscallCfg) (P : PackedIrProg) (a : Trail) (out : ByteArray × Nat) :
    ByteArray × Nat :=
  match P.getSlot a.t.pc with
  | .callSyscall h =>
    let (log, k) := out
    (if h = SYS_SOL_LOG then
      let b := (readGuestSlice c.vm a.t.mem (a.t.getReg 1) (a.t.getReg 2)).getD ByteArray.empty
      log ++ le32Bytes b.size.toUInt32 ++ b
    else log, k + 1)
  | _ => out

/-- What the prefix logs, for the host to log in its place (each line with its length before it), and how many system calls it makes. See `SlotSpecLogObs.lean` for the replay theorem. -/
def skippedCalls (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) : Nat → SlotSpec.Trail → ByteArray × Nat → ByteArray × Nat
  | 0, _, out => out
  | n + 1, a, out =>
    let out := recordSkippedCall c P a out
    match skipStep c allow M P a with
    | none => out
    | some b => skippedCalls c allow M P n b out

/-! ## 4. Soundness -/

/-- Entry code that passed with all system calls disabled passes under any host policy. -/
theorem skipRun_noCalls {c : SyscallCfg} {M : SysModel} {P : PackedIrProg} (allow : UInt32 → Bool)
    {n : Nat} {a b : Trail} (h : skipRun c (fun _ => false) M P n a = some b) :
    skipRun c allow M P n a = some b := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u, hu, hb⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨u, ?_, ih hb⟩
    cases a
    unfold skipStep at hu ⊢
    dsimp only at hu ⊢
    split at hu
    · rename_i hlt
      rw [ite_eq_left hlt]
      split at hu
      · cases hu
      · exact hu
    · cases hu

theorem certifyBehind_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {F : Finder (asProg P)} {n m : Nat} {a b : SlotSpec.Trail} {u : VmState} {L : BitSet}
    {ns : ByteArray} {S : BitSet} {use : SysUse} (ha : skipRun c allow M (openBase P) n ⟨env.template, env.marks, .start env.template env.marks, 0⟩ = some a)
    (h : certifyBehind c allow M env P F n m a u L ns S use = some b) (hui : u.mem.input = env.template.mem.input) (hro : u.mem.rodata = env.template.mem.rodata)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (a.k : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - (a.k - b.k : Nat))
    (hland : noKeptCallx P S = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (n + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := u.pc } L sys s) (f : Nat) :
    OutcomeObsEq (packedSemantics.runFuel { withLandings { P with entryPc := u.pc } L with slots := ns } sys (m + f) (reentryState st u cu)) (packedSemantics.runFuel P sys (n + f) st) := by
  unfold certifyBehind at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  split at h
  · cases h
  rename_i b' hb
  split at h
  rotate_left
  · cases h
  rename_i hk
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  obtain ⟨s, hs, r1, r2⟩ := reentry_run hM hX ha (skipRun_noCalls allow hb) k1 k2 g1 (Array.eq_empty_of_size_eq_zero g2) g3 hui hro (memRegionsEq_sound g4) hm hcu hd
  simp only [certifyAll, Bool.and_eq_true] at k3
  obtain ⟨⟨c1, c2⟩, c3⟩ := k3
  have hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true := fun i hi => certifyStatic_agrees M.stops _ ns S c1 i hi
  have e1 := (certified_sound M { P with entryPc := u.pc } L ns S use _ c1 c2 _ a.t a.T c3 sys hM hsys s hs
    (hland.imp id fun H => H s r1)).1 f
  have e2 : OutcomeObsEq (packedSemantics.runFuel { P with entryPc := u.pc } sys f s) (packedSemantics.runFuel P sys f s) :=
    runFuel_obsEq_of_stepRel (fun a b => a = b) (fun _ _ h => by rw [h]) (fun a b h => by subst h; exact stepOutcomeRel_eq_refl _) f s rfl
  have e3 := DirectEntries.run_eq P sys (everywhere P.numSlots) hag
  rw [r2 f]
  refine OutcomeObsEq.trans e1 (OutcomeObsEq.trans e2 (OutcomeObsEq.trans (OutcomeObsEq.symm (e3 f s)) ?_))
  have := r1 f
  show OutcomeObsEq (packedSemantics.runFuel (openBase P) sys f s) _
  rw [← this]
  exact e3 (n + f) st

/-- **Starting behind the prefix, end to end.** For every call `st` that matches the environment and can pay `r.needs` units: entering the residual in `reentryState st r.state cu`, with
`r.debit` units less, gives the outcome of the original program on `st`. The host's system calls are what `M` and `Exact` ask; an indirect call that the residual keeps enters one of its landing points. -/
theorem behindAt_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {F : Finder (asProg P)} {n : Nat} {r : Behind} (h : behindAt c allow M env P F n = some r)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat) :
    OutcomeObsEq (packedSemantics.runFuel r.spec.prog sys (r.extra + f) (reentryState st r.state cu)) (packedSemantics.runFuel P sys (r.steps + f) st) := by
  unfold behindAt at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨pl, -, ⟨p, entry⟩, -, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  cases h
  exact certifyBehind_sound ha hb rfl rfl hM hX hsys hm hcu hd hland f

theorem specializeBehind_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Behind} (h : specializeBehind c allow M env P = some r)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat) :
    OutcomeObsEq (packedSemantics.runFuel r.spec.prog sys (r.extra + f) (reentryState st r.state cu)) (packedSemantics.runFuel P sys (r.steps + f) st) := by
  obtain ⟨n, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact behindAt_sound h hM hX hsys hm hcu hd hland f

/-- The reference handler is exact. -/
theorem slotHandler_exact (c : SyscallCfg) (allow : UInt32 → Bool) : Exact c allow (slotHandler c) := fun _ _ _ _ h => h

#trjitt_verify_axioms certifyBehind_sound
#trjitt_verify_axioms specializeBehind_sound

end Trjitt.Ir.SlotSpecialize
