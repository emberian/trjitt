import Trjitt.AxiomGate
import Trjitt.Ir.DirectEntries
import Trjitt.Ir.SlotSpecCert
import Trjitt.Ir.SlotSpecCall
import Trjitt.Ir.SlotSpecFacts
import Trjitt.Ir.SlotSpecResume
import Trjitt.Ir.SlotSpecHost

/-!
# Assured per-slot partial evaluation (`Trjitt.Ir.SlotSpecialize`)

During one slot most of a program's initial state is frozen: registers at entry, the stack and
heap image, `.rodata`, and every input byte that is not per-call data (account count, keys,
owners, flags, mint and pool headers, the instruction discriminator). A `SlotEnv` holds that
frozen image as a concrete *template* state plus *marks* on the registers and bytes that vary
per call.

`specialize env P` partially evaluates `P` on the template:

1. it executes the template with marker tracking for as long as access addresses and faults
   depend on frozen values only (`SlotSpec.cstepOp`), through indirect calls whose target is known
   and system calls the model answers, forking at branches on per-call data and merging the paths
   where they meet again (`JoinExplore`);
2. it computes the set of slots reachable from the end of that prefix. If an indirect call is among
   them, so is every function whose address the program holds (`addressTaken`);
3. a loop whose exit depends on per-call data is closed at its head: the state there is widened until
   it covers the states that come around (`SlotSpec.Heads`);
4. it writes a residual program of identical layout in which every slot reachable neither by
   the prefix nor after it is an `exit` or a no-op (and, on request, every conditional branch the prefix
   always resolved the same way is an unconditional jump);
5. it certifies the residual (`SlotSpec.Certified`, `SlotSpec.certPrefix`) and returns the
   original program if certification fails.

Compute-unit accounting is preserved step for step: every rewritten slot is a single slot that
debits exactly one unit and moves to the same pc as the instruction it replaces, so the two
runs have identical states at every fuel, including every out-of-compute boundary.

`specializeProg_sound` is the guarantee. When no indirect call is reachable after the prefix it needs
no premise beyond matching the environment (`specializeProg_sound_callxFree`); otherwise the premise
is `CallsLand`: indirect calls enter functions whose address the program holds. `envelope_confined`
bounds the system calls and the invoked programs of every matching call. `recertify` re-validates an
existing residual for a new template in time proportional to the prefix length, so one compiled
residual serves every slot whose frozen image takes the same control path.
-/

namespace Trjitt.Ir.SlotSpecialize

open Trjitt.Sbpf Trjitt.Backend Trjitt.Ir.SlotSpec Trjitt.SvmSyscalls

/-! ## 1. Slot environments -/

/-- Frozen per-slot image: a concrete template state and the marks of what varies per call. -/
structure SlotEnv where
  template : VmState
  marks    : Marks
  maxSteps : Nat := 4096
  /-- Limit on forks at branches on per-call data (`0`: the prefix is one path). -/
  maxForks : Nat := 0
  /-- Rewrite branches the prefix always resolved one way into jumps. Off by default: the
      residual then differs from the input only in pruned slots, which keeps
      compare-and-branch fusion and block layout intact for the native backends. -/
  rewriteBranches : Bool := false

/-- `st` is an instance of the environment: same pc and call stack, registers and memory equal
    to the template wherever unmarked. Compute units are free. -/
def SlotEnv.Matches (env : SlotEnv) (st : VmState) : Prop :=
  PrefixRel env.marks st env.template

/-- Every slot is a landing point: what the exploration uses to follow indirect calls. -/
def everywhere (n : Nat) : BitSet := ⟨n, ⟨Array.replicate ((n + 7) / 8) 0xff⟩⟩

/-- `P` with landing points `L`. The landing set decides which indirect calls run in the packed
    slots, not what a run computes (`DirectEntries.run_eq`). -/
abbrev withLandings (P : PackedIrProg) (L : BitSet) : PackedIrProg := { P with leaders := L }

/-- Indirect calls of the run from `st` enter slots of `L` other than the entry pc of `P`: whenever
    the run stands at an indirect call to a slot of the program, that slot is one of them. -/
def CallsLand (P : PackedIrProg) (L : BitSet) (sys : SyscallHandler) (st : VmState) : Prop :=
  ∀ n vm, packedSemantics.runFuel (withLandings P L) sys n st = .halt .outOfCompute vm →
    vm.pc < P.numSlots → ∀ r, P.getSlot vm.pc = .callReg r → ¬ vm.getReg r < P.cfg.textVaddr →
      callxTarget P (vm.getReg r) < P.numSlots →
        L.test (callxTarget P (vm.getReg r)) = true ∧ callxTarget P (vm.getReg r) ≠ P.entryPc

/-! ## 2. Functions whose address the program holds (untrusted) -/

/-- Mark the slot the address `v` names, when it is the first slot of an instruction. -/
def markAddr (P : PackedIrProg) (v : UInt64) (L : BitSet) : BitSet :=
  let d := v - P.cfg.textVaddr
  if v ≥ P.cfg.textVaddr && d &&& 7 == 0 && (d >>> 3).toNat < P.numSlots &&
      !(P.getSlot (d >>> 3).toNat == .empty) then L.set (d >>> 3).toNat
  else L

/-- Slots named by the constants of the text. -/
def textAddrs (P : PackedIrProg) : Nat → BitSet → BitSet
  | 0, L => L
  | n + 1, L => textAddrs P n (match P.getSlot n with | .lddw _ v => markAddr P v L | _ => L)

/-- Slots named by the 8-aligned words of a read-only region (tables of function pointers). -/
def dataAddrs (P : PackedIrProg) (d : ByteArray) (o : Nat) : Nat → BitSet → BitSet
  | 0, L => L
  | n + 1, L =>
    dataAddrs P d o n (if o + 8 * n + 8 ≤ d.size then markAddr P (readU64LE d (o + 8 * n)) L else L)

/-- Functions whose address the program holds: in a constant of its text or in a word of its
    read-only data. -/
def addressTaken (P : PackedIrProg) (ro : MemRegion) : BitSet :=
  dataAddrs P ro.data ((8 - (ro.vaddr &&& 7).toNat) % 8) (ro.data.size / 8 + 1)
    (textAddrs P P.numSlots (BitSet.empty P.numSlots))

/-! ## 3. Analysis (untrusted): prefix trace, kept set, residual slots -/

/-- `1` taken, `2` not taken, `0` not a conditional branch. -/
def branchOutcome (op : IrOpView) (t : VmState) : UInt8 :=
  match op with
  | .jcc64Imm c dst _ imm => if evalJcc64 c (t.getReg dst) (sext32To64 imm) then 1 else 2
  | .jcc64Reg c dst src _ => if evalJcc64 c (t.getReg dst) (t.getReg src) then 1 else 2
  | .jcc32Imm c dst _ imm => if evalJcc32 c (t.getReg dst) (sext32To64 imm) then 1 else 2
  | .jcc32Reg c dst src _ => if evalJcc32 c (t.getReg dst) (t.getReg src) then 1 else 2
  | _ => 0

/-- Per-pc decision table: `0` unvisited, `1` always taken, `2` never taken, `3` both. -/
@[inline] def mergeDec (dec : ByteArray) (pc : Nat) (o : UInt8) : ByteArray :=
  if o == 0 then dec
  else
    let cur := dec.get! pc
    if cur == 0 then dec.set! pc o
    else if cur == o then dec
    else dec.set! pc 3

/-- Accumulator of the prefix exploration. -/
structure Acc where
  path   : BitSet
  dec    : ByteArray
  /-- Leaf pcs and the return addresses of their call stacks. -/
  seeds  : Array Nat
  /-- Leaf pcs (for reporting). -/
  leaves : Array Nat
  budget : Nat
  forksLeft : Nat
  steps  : Nat
  forks  : Nat
  joins  : Nat
  /-- Targets of the indirect calls the prefix followed. -/
  targets : Array Nat := #[]
  targetSet : Std.HashSet Nat := {}
  /-- Paths that end at a system call that stops the program, or at a division by zero. -/
  stops  : Nat := 0
  /-- Paths that end in a state a recorded loop head covers. -/
  closed : Nat := 0
  use    : SysUse := {}
  /-- Functions whose calls were taken in one step (`SlotSpec.sumUp`). -/
  whole  : Array Nat := #[]
  wholeSet : Std.HashSet Nat := {}
  heads  : Heads
  deriving Inhabited

/-- Record what the certificate has to know about a step the evaluator took. -/
@[inline] def Acc.noteOp (acc : Acc) (B : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) : Acc :=
  match op with
  | .callReg r =>
    let tgt := callxTarget B (t.getReg r)
    if acc.targetSet.contains tgt then acc
    else { acc with targets := acc.targets.push tgt, targetSet := acc.targetSet.insert tgt }
  | .callSyscall h => { acc with use := acc.use.note B.cfg h t T }
  | _ => acc

@[inline] def Acc.leaf (acc : Acc) (pc : Nat) (frames : Array CallFrame) : Acc :=
  { acc with
    seeds := frames.foldl (fun s f => s.push f.returnPc) (acc.seeds.push pc)
    leaves := acc.leaves.push pc }

/-- One template step of the exploration. A path ends where the evaluator refuses to step, when
    the step budget is used up, and at a branch on per-call data once the fork limit is reached.
    `SlotSpec.certStep` takes the same decisions while checking. -/
def exploreStep (M : SysModel) (B : PackedIrProg) (C : CallTable M.stops B) (x : PrefixState) (acc : Acc) :
    Except Unit (JoinExplore.Out PrefixState × Acc) :=
  match acc.heads.arrive x with
  | none => .ok (.done, { acc with closed := acc.closed + 1 })
  | some (⟨t, T⟩, heads) =>
    let acc := { acc with heads }
    let pc := t.pc
    let fr := t.frames
    if ¬ pc < B.numSlots ∨ acc.budget = 0 then .ok (.done, acc.leaf pc fr)
    else
      let op := B.getSlot pc
      match forkOff T op with
      | some off =>
        if acc.forksLeft = 0 then .ok (.done, acc.leaf pc fr)
        else
          .ok (.two ⟨{ t with pc := jumpTargetPc pc off }, T⟩ ⟨{ t with pc := pc + 1 }, T⟩,
            { acc with path := acc.path.set pc, dec := acc.dec.set! pc 3, budget := acc.budget - 1,
                       forksLeft := acc.forksLeft - 1, steps := acc.steps + 1,
                       forks := acc.forks + 1, heads := acc.heads.note B op t false })
      | none =>
        match C.step t T with
        | some (f, y, z) =>
          let acc := if acc.wholeSet.contains f then acc
            else { acc with whole := acc.whole.push f, wholeSet := acc.wholeSet.insert f }
          .ok (match z with | none => .one y | some x => .two y x,
            { acc with path := acc.path.set pc, budget := acc.budget - 1, steps := acc.steps + 1, heads := acc.heads.behind (pc + 1) z })
        | none =>
        if trapsAt op t T then .ok (.done, { acc with path := acc.path.set pc, stops := acc.stops + 1 }) else
        let o := branchOutcome op t
        let noted := acc.noteOp B op t T
        if stopsAt M op then .ok (.done, { noted with path := noted.path.set pc, stops := noted.stops + 1 })
        else
        let heads := acc.heads.note B op t true
        match cstepOp M B op t T with
        | some (t', T') =>
          .ok (.one ⟨t', T'⟩,
            { noted with path := noted.path.set pc, dec := mergeDec noted.dec pc o,
                         budget := noted.budget - 1, steps := noted.steps + 1, heads })
        | none => .ok (.done, acc.leaf pc fr)

def exploreMachine (M : SysModel) (B : PackedIrProg) (C : CallTable M.stops B) : JoinExplore.Machine PrefixState Acc Unit :=
  { prefixMachine B (exploreStep M B C) (fun _ => ()) with
    joined := fun acc => { acc with joins := acc.joins + 1 } }

/-- Worklist closure of the kept set under the static successors of `B`. -/
def closureLoop (stops : UInt32 → Bool) (B : PackedIrProg) : Nat → Array Nat → BitSet → BitSet
  | 0, _, seen => seen
  | fuel + 1, todo, seen =>
    if todo.isEmpty then seen
    else
      let pc := todo.back!
      let todo := todo.pop
      if pc < B.numSlots && !seen.test pc then
        let seen := seen.set pc
        let todo :=
          match B.getSlot pc with
          | .ja off => todo.push (jumpTargetPc pc off)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            (todo.push (jumpTargetPc pc off)).push (pc + 1)
          | .callImm tgt => (todo.push tgt.toNat).push (pc + 1)
          | .exit | .empty => todo
          | .callSyscall h => if stops h then todo else todo.push (pc + 1)
          | .lddw _ _ => todo.push (pc + 2)
          | _ => todo.push (pc + 1)
        closureLoop stops B fuel todo seen
      else closureLoop stops B fuel todo seen

/-- Residual slot for `pc`: kept slots and prefix slots unchanged (with `rewrite`, prefix-only
    branches with one outcome become jumps); every other slot becomes `fill`. A matching call never
    reaches such a slot, so its content is free. -/
def buildLoop (B : PackedIrProg) (S path : BitSet) (dec : ByteArray) (rewrite : Bool) (fill : IrOpView) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, R => R
  | n + 1, pc, R =>
    let R :=
      if S.test pc then R
      else if path.test pc then
        let d := dec.get! pc
        if rewrite && (d == 1 || d == 2) then
          match B.getSlot pc with
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            R.setSlot pc (.ja (if d == 1 then off else 0))
          | _ => R
        else R
      else
        match B.getSlot pc with
        | .empty | .lddw _ _ => R
        | _ => R.setSlot pc fill
    buildLoop B S path dec rewrite fill n (pc + 1) R

/-! ## 4. Certification (trusted, proved) -/

/-- No kept slot is an indirect call. -/
def noKeptCallx (B : PackedIrProg) (S : BitSet) : Bool :=
  allBelow (fun pc => !S.test pc ||
    (match B.getSlot pc with | .callReg _ => false | _ => true)) B.numSlots

theorem noKeptCallx_spec (B : PackedIrProg) (S : BitSet) (h : noKeptCallx B S = true) :
    ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc ≠ .callReg r := by
  intro pc hpc hS r hr
  have := allBelow_spec _ _ h pc hpc
  simp only [hS, Bool.not_true, Bool.false_or, hr] at this
  cases this

/-- Environment-independent checks on a candidate residual slot array `ns` and kept set `S`. -/
def certifyStatic (stops : UInt32 → Bool) (B : PackedIrProg) (ns : ByteArray) (S : BitSet) : Bool :=
  let R : PackedIrProg := { B with slots := ns }
  decide (ns.size = B.slots.size) &&
  (DirectEntries.scan B B.numSlots 0 (BitSet.empty B.numSlots)).isSome &&
  allBelow (fun q => (R.getSlot q == .empty) == (B.getSlot q == .empty)) (B.slots.size / 16) &&
  allBelow (fun pc => !S.test pc ||
    (R.getSlotRaw pc == B.getSlotRaw pc && succsOk stops S B.numSlots pc (B.getSlot pc))) B.numSlots &&
  (noKeptCallx B S ||
    allBelow (fun x => !B.isLeader x || x == B.entryPc || S.test x) B.numSlots)

theorem getSlot_oob (p : PackedIrProg) (q : Nat) (h : ¬ 16 * q + 16 ≤ p.slots.size) :
    p.getSlot q = .empty := by
  unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
  simp only [h, ↓reduceIte]
  rfl

theorem getSlot_eq_of_raw (p q : PackedIrProg) (pc : Nat) (h : p.getSlotRaw pc = q.getSlotRaw pc) :
    p.getSlot pc = q.getSlot pc := by
  unfold PackedIrProg.getSlot
  rw [h]

theorem scan_agrees (B : PackedIrProg)
    (h : (DirectEntries.scan B B.numSlots 0 (BitSet.empty B.numSlots)).isSome = true) :
    ∀ i, i < B.numSlots → DirectEntries.agrees B i = true := by
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
  intro i hi
  exact DirectEntries.scan_ok B out _ _ _ hout i (by omega) (by omega)

theorem certifyStatic_sound (stops : UInt32 → Bool) (B : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (h : certifyStatic stops B ns S = true) : Certified stops B { B with slots := ns } S := by
  simp only [certifyStatic, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hsz, hscan⟩, hemp⟩, hkept⟩, hcalls⟩ := h
  have hempS := allBelow_spec _ _ hemp
  have hkeptS := allBelow_spec _ _ hkept
  refine
    { hdr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsz⟩
      canon := ?_
      emp := ?_
      same := ?_
      closed := ?_
      calls := ?_ }
  · intro pc hpc
    have hag := scan_agrees B hscan pc hpc
    unfold DirectEntries.agrees at hag
    cases hem : (B.getSlot pc == .empty) with
    | true =>
      left
      cases hh : B.getSlot pc <;> rw [hh] at hem <;> first | rfl | cases hem
    | false =>
      right
      simp only [hem, Bool.false_eq_true, ↓reduceIte] at hag
      unfold DirectEntries.decoded at hag
      cases hd : decodeAtWithMode B.version B.rawText pc B.version.staticSyscalls with
      | error err => simp [hd] at hag
      | ok i =>
        simp only [hd, decide_eq_true_eq] at hag
        exact ⟨i, rfl, hag⟩
  · intro q
    by_cases hq : q < B.slots.size / 16
    · have := hempS q hq
      simpa using this
    · have h1 : ¬ 16 * q + 16 ≤ B.slots.size := by omega
      have h2 : ¬ 16 * q + 16 ≤ ({ B with slots := ns } : PackedIrProg).slots.size := by
        show ¬ 16 * q + 16 ≤ ns.size
        omega
      rw [getSlot_oob _ q h1, getSlot_oob _ q h2]
  · intro pc hpc hS
    have := hkeptS pc hpc
    simp only [hS, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact getSlot_eq_of_raw _ _ pc this.1
  · intro pc hpc hS
    have := hkeptS pc hpc
    simp only [hS, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  · intro pc hpc hS r hr x hx hl hne
    rw [Bool.or_eq_true] at hcalls
    rcases hcalls with hfree | hall
    · exact absurd hr (noKeptCallx_spec B S hfree pc hpc hS r)
    · have := allBelow_spec _ _ hall x hx
      simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
      exact this.resolve_left hne

theorem certifyStatic_agrees (stops : UInt32 → Bool) (B : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (h : certifyStatic stops B ns S = true) : ∀ i, i < B.numSlots → DirectEntries.agrees B i = true := by
  simp only [certifyStatic, Bool.and_eq_true, decide_eq_true_eq] at h
  exact scan_agrees B h.1.1.1.2

/-! ## 5. The specializer -/

/-- Result of specialization. `certified = false` means `prog` is the unmodified input. -/
structure SpecResult where
  prog      : PackedIrProg
  certified : Bool
  /-- No indirect call is reachable after the prefix: the guarantee has no premise on the run. -/
  callxFree : Bool
  /-- The system calls and invoked programs of every matching call (`envelope_confined`). -/
  use       : SysUse
  /-- Template steps evaluated, over all paths of the prefix. -/
  steps     : Nat
  /-- Kept set: slots reachable after the prefix. -/
  keep      : BitSet
  /-- Slots executed by the prefix. -/
  path      : BitSet
  /-- Forks at branches on per-call data. -/
  forks     : Nat
  /-- Merges of paths that met again. -/
  joins     : Nat
  /-- Pcs at which the paths of the prefix end. -/
  leaves    : Array Nat
  deriving Inhabited

/-- Certify the residual with landing points `L` and kept set `S`. -/
def certifyAll (M : SysModel) (P : PackedIrProg) (F : Finder (asProg P)) (L : BitSet) (ns : ByteArray) (S : BitSet) (u : SysUse)
    (lim : PrefixLimits) (t : VmState) (T : Marks) : Bool :=
  certifyStatic M.stops (withLandings P L) ns S && u.covers (withLandings P L) S &&
  certPrefix M (u.obs P.cfg) (withLandings P L) { withLandings P L with slots := ns } (callTable (withLandings P L) M.stops F) S lim t T

/-- An uncertified candidate: landing points, kept set, residual slots and system calls. -/
structure Plan where
  L   : BitSet
  S   : BitSet
  ns  : ByteArray
  use : SysUse
  acc : Acc

/-- Explore the prefix and lay out the residual. If an indirect call stays reachable, every function
    whose address the program holds is a landing point and is kept. -/
def plan (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (F : Finder (asProg P)) : Option Plan :=
  let start : Acc :=
    { path := BitSet.empty P.numSlots, dec := zeroByteArray P.numSlots, seeds := #[], leaves := #[],
      heads := Heads.start (withLandings P (everywhere P.numSlots)), budget := env.maxSteps, forksLeft := env.maxForks, steps := 0, forks := 0, joins := 0 }
  match JoinExplore.explore (exploreMachine M (withLandings P (everywhere P.numSlots)) (callTable (withLandings P (everywhere P.numSlots)) M.stops F)) prefixPolicy
      (prefixFuel env.maxSteps) ⟨env.template, env.marks⟩ start with
  | .error _ => none
  | .ok acc =>
    let close (seeds : Array Nat) :=
      closureLoop M.stops P (2 * P.numSlots + seeds.size + 1) seeds (BitSet.empty P.numSlots)
    let near := acc.targets.push P.entryPc
    -- a function that was taken in one step runs all the same
    let seeds := acc.seeds ++ acc.whole
    let S0 := close seeds
    -- Without a kept indirect call the backends drop what the entry does not reach, and `exit` has no
    -- successor. Otherwise they emit every block: a run of no-ops is one small block, not one a slot.
    let free := noKeptCallx P S0
    let fill : IrOpView := if free then .exit else .nop 1
    let (L, S) :=
      if free then (near.foldl BitSet.set (BitSet.empty P.numSlots), S0)
      else
        let L := near.foldl BitSet.set (addressTaken P env.template.mem.rodata)
        (L, close (P.numSlots.fold (fun x _ a => if L.test x && x != P.entryPc then a.push x else a) seeds))
    some { L, S, acc, use := SysUse.keep P S P.numSlots acc.use,
           ns := (buildLoop P S acc.path acc.dec env.rewriteBranches fill P.numSlots 0 P).slots }

def specialize (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : SpecResult :=
  let unspec : SpecResult :=
    ⟨P, false, false, { openCpi := true }, 0, BitSet.empty 0, BitSet.empty 0, 0, 0, #[]⟩
  let F := Finder.make (asProg P)
  match plan M env P F with
  | none => unspec
  | some p =>
    if certifyAll M P F p.L p.ns p.S p.use ⟨env.maxSteps, env.maxForks⟩ env.template env.marks then
      ⟨{ withLandings P p.L with slots := p.ns }, true, noKeptCallx P p.S, p.use, p.acc.steps, p.S,
        p.acc.path, p.acc.forks, p.acc.joins, p.acc.leaves⟩
    else unspec

/-- The residual program of `P` for the slot environment `env`. -/
def specializeProg (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : PackedIrProg :=
  (specialize M env P).prog

/-- Re-validate an existing specialization of `P` for a new environment of the same program: only the
    prefix is replayed. -/
def recertify (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (old : SpecResult) : Bool :=
  certPrefix M (old.use.obs P.cfg) (withLandings P old.prog.leaders) old.prog (callTable (withLandings P old.prog.leaders) M.stops (Finder.make (asProg P))) old.keep
    ⟨env.maxSteps, env.maxForks⟩ env.template env.marks

/-! ## 6. Soundness -/

/-- What a certificate establishes, for every handler the model is sound for and every matching state:
    the residual is exchangeable for `P`, and the outcome of `P` depends on the handler through the
    calls `u` allows only. -/
theorem certified_sound (M : SysModel) (P : PackedIrProg) (L : BitSet) (ns : ByteArray) (S : BitSet)
    (u : SysUse) (C : CallTable M.stops (withLandings P L)) (hstatic : certifyStatic M.stops (withLandings P L) ns S = true)
    (hcov : u.covers (withLandings P L) S = true) (lim : PrefixLimits) (t : VmState) (T : Marks)
    (hprefix : certPrefix M (u.obs P.cfg) (withLandings P L) { withLandings P L with slots := ns } C S
      lim t T = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : PrefixRel T st t) (hland : noKeptCallx P S = true ∨ CallsLand P L sys st) :
    (∀ fuel, OutcomeObsEq
      (packedSemantics.runFuel { withLandings P L with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st)) ∧
    ∀ sys' : SyscallHandler, (∀ h s, u.Allows P.cfg h s → sys' h s = sys h s) →
      ∀ fuel, OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st) := by
  have hc := certifyStatic_sound M.stops (withLandings P L) ns S hstatic
  have hag := certifyStatic_agrees M.stops (withLandings P L) ns S hstatic
  have hbase : ∀ (sy : SyscallHandler) f, OutcomeObsEq
      (packedSemantics.runFuel (withLandings P L) sy f st) (packedSemantics.runFuel P sy f st) :=
    fun sy f => DirectEntries.run_eq P sy L hag f st
  obtain ⟨V, hpre, hV⟩ := certPrefix_pre M _ (withLandings P L) _ C S lim t T hprefix
  have hk : KeptCallsLand (withLandings P L) S sys { vm := st } := by
    rcases hland with hfree | hl
    · exact keptCallsLand_of_none (B := withLandings P L)
        (fun pc hpc hS r => noKeptCallx_spec P S hfree pc hpc hS r) sys _
    · exact fun n vm hr hlt _ r hop hlo hhi => hl n vm hr hlt r hop hlo hhi
  refine ⟨fun fuel => OutcomeObsEq.trans
    (certified_sim M _ (withLandings P L) _ C S V hV hc sys hM hsys t T hpre st hm hk fuel) (hbase sys fuel),
    fun sys' hsame fuel => ?_⟩
  exact OutcomeObsEq.trans (OutcomeObsEq.symm (hbase sys' fuel)) (OutcomeObsEq.trans
    (certified_confined M _ (withLandings P L) _ C S V hV hc sys sys' hM hsys (u.Allows P.cfg)
      (fun h s t T hr ho => u.obs_sound P.cfg h s t T hr ho)
      (fun pc hpc hS h hop s => SysUse.covers_sound hcov P.cfg pc hpc hS h hop s) hsame t T hpre st hm
      hk fuel) (hbase sys fuel))

/-- The premise on indirect calls: none is kept, or they enter landing points of the residual. -/
def SpecResult.Lands (res : SpecResult) (P : PackedIrProg) (sys : SyscallHandler) (st : VmState) : Prop :=
  res.callxFree = true ∨ CallsLand P res.prog.leaders sys st

/-- What `certified = true` records. -/
theorem specialize_spec (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (h : (specialize M env P).certified = true) :
    ∃ L ns, (specialize M env P).prog = { withLandings P L with slots := ns } ∧
      certifyStatic M.stops (withLandings P L) ns (specialize M env P).keep = true ∧
      (specialize M env P).use.covers (withLandings P L) (specialize M env P).keep = true ∧
      certPrefix M ((specialize M env P).use.obs P.cfg) (withLandings P L)
        { withLandings P L with slots := ns } (callTable (withLandings P L) M.stops (Finder.make (asProg P))) (specialize M env P).keep ⟨env.maxSteps, env.maxForks⟩
        env.template env.marks = true ∧
      (specialize M env P).callxFree = noKeptCallx P (specialize M env P).keep := by
  revert h
  unfold specialize
  dsimp only
  split
  · intro h; cases h
  split
  · rename_i hcert
    intro _
    simp only [certifyAll, Bool.and_eq_true] at hcert
    exact ⟨_, _, rfl, hcert.1.1, hcert.1.2, hcert.2, rfl⟩
  · intro h; cases h

theorem specialize_uncertified (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (h : ¬ (specialize M env P).certified = true) : (specialize M env P).prog = P := by
  revert h
  unfold specialize
  dsimp only
  split
  · intro _; rfl
  split
  · intro h; exact absurd rfl h
  · intro _; rfl

/-- **Soundness of per-slot partial evaluation.** For every state `st` matching the slot
    environment and every handler the syscall model is sound for, the specialized program and the
    original program produce the same outcome at every fuel: same halt code, pc, remaining compute
    units, call stack and memory, and the same `r0` on success. If the residual keeps an indirect
    call, indirect calls of the run must enter its landing points. -/
theorem specializeProg_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hland : (specialize M env P).Lands P sys st) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  unfold specializeProg
  by_cases hcert : (specialize M env P).certified = true
  · obtain ⟨L, ns, hprog, h1, h2, h3, h4⟩ := specialize_spec M env P hcert
    unfold SpecResult.Lands at hland
    rw [h4, hprog] at hland
    rw [hprog]
    exact (certified_sound M P L ns _ _ _ h1 h2 _ env.template env.marks h3 sys hM hsys st hm hland).1 fuel
  · rw [specialize_uncertified M env P hcert]
    exact OutcomeObsEq.refl _

/-- When no indirect call is reachable after the prefix, matching the environment is enough. -/
theorem specializeProg_sound_callxFree (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hfree : (specialize M env P).callxFree = true) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  specializeProg_sound M env P sys hM hsys st hm (Or.inl hfree) fuel

/-- **The system calls of an envelope.** On every matching call the outcome of the *original*
    program depends on the handler only through calls `(specialize M env P).use` allows: replacing the
    handler by any other that agrees on those leaves it unchanged. With `use.cpiFree` the program is a
    leaf; with `use.openCpi = false` it invokes no program outside `use.callees`. -/
theorem envelope_confined (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hcert : (specialize M env P).certified = true) (sys sys' : SyscallHandler) (hM : M.Sound sys)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (hland : (specialize M env P).Lands P sys st)
    (hsame : ∀ h s, (specialize M env P).use.Allows P.cfg h s → sys' h s = sys h s) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st) := by
  obtain ⟨L, ns, hprog, h1, h2, h3, h4⟩ := specialize_spec M env P hcert
  unfold SpecResult.Lands at hland
  rw [h4, hprog] at hland
  exact (certified_sound M P L ns _ _ _ h1 h2 _ env.template env.marks h3 sys hM hsys st hm hland).2
    sys' hsame fuel

/-- **A leaf envelope.** With `use.cpiFree` the outcome is independent of what a cross-program
    invocation would do. -/
theorem envelope_leaf (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hcert : (specialize M env P).certified = true) (hleaf : (specialize M env P).use.cpiFree = true)
    (sys sys' : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hland : (specialize M env P).Lands P sys st)
    (hsame : ∀ h, isCpiHash h = false → sys' h = sys h) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st) :=
  envelope_confined M env P hcert sys sys' hM hsys st hm hland
    (fun h s ha => by rw [hsame h (SysUse.allows_not_cpi hleaf ha)]) fuel

/-- Re-certification transfers both guarantees of a specialization to a new environment. -/
theorem recertify_sound (M : SysModel) (env env' : SlotEnv) (P : PackedIrProg)
    (hcert : (specialize M env P).certified = true)
    (hre : recertify M env' P (specialize M env P) = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env'.Matches st) (hland : (specialize M env P).Lands P sys st) :
    (∀ fuel, OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st)) ∧
    ∀ sys' : SyscallHandler, (∀ h s, (specialize M env P).use.Allows P.cfg h s → sys' h s = sys h s) →
      ∀ fuel, OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st) := by
  obtain ⟨L, ns, hprog, h1, h2, _, h4⟩ := specialize_spec M env P hcert
  unfold recertify at hre
  unfold SpecResult.Lands at hland
  unfold specializeProg
  rw [h4, hprog] at hland
  rw [hprog] at hre ⊢
  exact certified_sound M P L ns _ _ _ h1 h2 _ env'.template env'.marks hre sys hM hsys st hm hland

/-- The specialized program keeps the layout of the original. -/
theorem specializeProg_numSlots (M : SysModel) (env : SlotEnv) (P : PackedIrProg) :
    (specializeProg M env P).numSlots = P.numSlots := by
  unfold specializeProg
  by_cases hcert : (specialize M env P).certified = true
  · obtain ⟨L, ns, hprog, _⟩ := specialize_spec M env P hcert
    rw [hprog]
  · rw [specialize_uncertified M env P hcert]

/-! ## 7. Snapshot resume -/

/-- `P` entered at `pc`: same slots, `pc` added to the landing set and made the entry. -/
def resumeBase (P : PackedIrProg) (pc : Nat) : PackedIrProg :=
  { P with entryPc := pc, leaders := P.leaders.set pc }

theorem stepOutcomeRel_eq_refl (o : PackedStepOutcome) :
    StepOutcomeRel (fun a b => a = b) o o := by
  cases o with
  | halt _ _ => exact ⟨rfl, rfl⟩
  | cont _ => exact rfl
  | contSpan _ _ _ => exact ⟨rfl, rfl, fun _ => rfl⟩
  | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Entering elsewhere does not change what the program computes from a given state. -/
theorem resumeBase_run (P : PackedIrProg) (pc : Nat)
    (hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    OutcomeObsEq (packedSemantics.runFuel (resumeBase P pc) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  have h1 : OutcomeObsEq (packedSemantics.runFuel (resumeBase P pc) sys fuel st)
      (packedSemantics.runFuel { P with leaders := P.leaders.set pc } sys fuel st) :=
    runFuel_obsEq_of_stepRel (fun a b => a = b) (fun _ _ h => by rw [h])
      (fun a b h => by subst h; exact stepOutcomeRel_eq_refl _) fuel st rfl
  exact OutcomeObsEq.trans h1 (DirectEntries.run_eq P sys _ hag fuel st)

/-- At each empty call stack remember the latest clean prefix. The resume
search needs just its length. Callers that want a snapshot can keep it as well. -/
@[specialize] private def cleanTraceWith {α : Type} (save : Nat → VmState → Marks → α)
    (M : SysModel) (P : PackedIrProg) : Nat → VmState → Marks → Nat → α → α
  | 0, _, _, _, best => best
  | fuel + 1, t, T, k, best =>
    let op := P.getSlot t.pc
    if t.pc < P.numSlots ∧ cleanStep P op t T = true then
      match cstepOp M P op t T with
      | none => best
      | some (t', T') =>
        cleanTraceWith save M P fuel t' T' (k + 1) (if t'.frames.isEmpty then save (k + 1) t' T' else best)
    else best

/-- Length, end state and end marks of the longest clean template run of at most
    `fuel` steps that ends with an empty call stack. -/
def cleanTrace (M : SysModel) (P : PackedIrProg) :=
  cleanTraceWith (fun k t T => (k, t, T)) M P

/-- Keeping an earlier state alive here would force the next step to copy its arrays. -/
def cleanTraceLen (M : SysModel) (P : PackedIrProg) :=
  cleanTraceWith (fun k _ _ => k) M P

theorem cleanTraceLen_eq (M : SysModel) (P : PackedIrProg) (fuel : Nat) (t : VmState) (T : Marks)
    (k : Nat) (best : Nat × VmState × Marks) :
    cleanTraceLen M P fuel t T k best.1 = (cleanTrace M P fuel t T k best).1 := by
  unfold cleanTraceLen cleanTrace
  induction fuel generalizing t T k best with
  | zero => rfl
  | succ fuel ih =>
    rw [cleanTraceWith, cleanTraceWith]
    dsimp only
    split
    · split
      · rfl
      · split
        · exact ih _ _ _ (k + 1, _, _)
        · exact ih _ _ _ best
    · rfl

/-- A snapshot-resume specialization: skip `steps` clean prefix steps, enter the residual
    `spec.prog` in `state` (with the call's own input and compute budget, see `resumeState`). -/
structure ResumeSpec where
  ok    : Bool
  steps : Nat
  state : VmState
  marks : Marks
  spec  : SpecResult
  deriving Inhabited

/-- Environment at the resume point. -/
def resumeEnv (env : SlotEnv) (tj : VmState) (Tj : Marks) : SlotEnv :=
  { env with template := tj, marks := Tj }

def specializeResume (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : ResumeSpec :=
  let j := cleanTraceLen M P env.maxSteps env.template env.marks 0 0
  match cleanRun M P j env.template env.marks with
  | none => ⟨false, 0, env.template, env.marks, default⟩
  | some (tj, Tj) =>
    let spec := specialize M (resumeEnv env tj Tj) (resumeBase P tj.pc)
    ⟨spec.certified && decide (tj.regs.size ≤ 256) && spec.prog.isLeader tj.pc, j, tj, Tj, spec⟩

/-- Re-validate a resume specialization for a new frozen image: recompute the snapshot (`j`
    clean steps) and replay the residual's prefix from it. Returns the new snapshot. -/
def recertifyResume (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (old : ResumeSpec) :
    Option VmState :=
  match cleanRun M P old.steps env.template env.marks with
  | none => none
  | some (tj, Tj) =>
    if tj.pc = old.state.pc ∧ tj.regs.size ≤ 256 ∧
        recertify M (resumeEnv env tj Tj) (resumeBase P tj.pc) old.spec = true
    then some tj else none

theorem subOnes_pos (c : Int64) : ∀ (j k : Nat), (j : Int) ≤ c.toInt → k < j →
    (subOnes k c).toInt = c.toInt - k
  | _, 0, _, _ => by simp [subOnes]
  | j, k + 1, hj, hk => by
    have ih := subOnes_pos c j k hj (by omega)
    have hlo : (-2 ^ 63 : Int) ≤ c.toInt := Int64.le_toInt c
    have hhi : c.toInt < 2 ^ 63 := Int64.toInt_lt c
    show (subOnes k c - 1).toInt = c.toInt - ((k + 1 : Nat) : Int)
    rw [Int64.toInt_sub, ih]
    have h1 : (1 : Int64).toInt = 1 := rfl
    rw [h1]
    have : Int.bmod (c.toInt - (k : Int) - 1) (2 ^ 64) = c.toInt - (k : Int) - 1 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [this]
    omega

/-- The budget condition a host checks before resuming: the call can pay for the skipped
    steps. -/
theorem budget_covers (c : Int64) (j : Nat) (h : (j : Int) ≤ c.toInt) :
    ∀ k, k < j → ¬ subOnes k c ≤ 0 := by
  intro k hk hle
  have hv := subOnes_pos c j k h hk
  have : (subOnes k c).toInt ≤ (0 : Int64).toInt := Int64.le_iff_toInt_le.mp hle
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [hv, h0] at this
  omega

/-- **Snapshot resume, end to end.** Let `rs = specializeResume M env P` with `rs.ok`. For
    every call `st` matching the environment whose compute budget is at least `rs.steps`,
    entering the residual `rs.spec.prog` in `resumeState st rs.state rs.steps` gives, at every
    fuel `n`, the outcome of the original program on `st` at fuel `rs.steps + n`. If the residual
    keeps an indirect call, indirect calls after the skipped steps must enter its landing points. -/
theorem specializeResume_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hclean : env.marks.Clean) (hok : (specializeResume M env P).ok = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st)
    (hcu : ((specializeResume M env P).steps : Int) ≤ st.cu.toInt)
    (hland : (specializeResume M env P).spec.Lands (resumeBase P (specializeResume M env P).state.pc)
      sys (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
    (n : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (specializeResume M env P).spec.prog sys n
        (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
      (packedSemantics.runFuel P sys ((specializeResume M env P).steps + n) st) := by
  revert hok hcu hland
  unfold specializeResume
  generalize cleanTraceLen M P env.maxSteps env.template env.marks 0 0 = j
  dsimp only
  cases hrun : cleanRun M P j env.template env.marks with
  | none => intro hok; exact absurd hok (by simp)
  | some r =>
    obtain ⟨tj, Tj⟩ := r
    dsimp only
    intro hok hcu hland
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hcert, hsz⟩, _⟩ := hok
    obtain ⟨hmatch, hruns⟩ := snapshotResume_sound M P sys env.marks hclean j env.template tj Tj
      hrun hsz st hm (budget_covers st.cu j hcu)
    obtain ⟨L, ns, _, hst, _⟩ := specialize_spec M (resumeEnv env tj Tj) (resumeBase P tj.pc) hcert
    have hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true :=
      fun i hi => certifyStatic_agrees M.stops (withLandings (resumeBase P tj.pc) L) ns _ hst i hi
    have h1 := specializeProg_sound M (resumeEnv env tj Tj) (resumeBase P tj.pc) sys hM hsys
      (resumeState st tj j) hmatch hland n
    have h2 := resumeBase_run P tj.pc hag sys n (resumeState st tj j)
    have h3 : packedSemantics.runFuel P sys n (resumeState st tj j) =
        packedSemantics.runFuel P sys (j + n) st := (hruns n).symm
    rw [← h3]
    exact OutcomeObsEq.trans h1 h2

/-! ## 6. Direct-mapped `extRegions` account environments -/

/-- Build a `SlotEnv` whose template maps direct-mapped account subregions (`extRegions`, e.g.
    `[88B header, account data]` separated by 10,240-byte unmapped growth gaps with per-region
    `writable` flags) paired with per-subregion marker arrays `extMarks`. -/
def SlotEnv.ofExtRegions (template : VmState) (inputMask : ByteArray)
    (extRegions : Array MemRegion) (extMarks : Array ByteArray)
    (maxSteps : Nat := 4096) (maxForks : Nat := 0) (rewriteBranches : Bool := false) : SlotEnv :=
  { template := { template with mem := { template.mem with extRegions := extRegions } }
    marks := {
      regs  := ⟨Array.replicate 16 0⟩
      stack := ⟨Array.replicate template.mem.stack.data.size 0⟩
      heap  := ⟨Array.replicate template.mem.heap.data.size 0⟩
      input := inputMask
      ext   := extMarks }
    maxSteps
    maxForks
    rewriteBranches }

/-- A concrete call `st` with direct-mapped `extRegions` matches `SlotEnv.ofExtRegions` whenever
    its flat regions agree off `inputMask` and each external subregion agrees in `(vaddr, writable,
    size)` and unmarked bytes. -/
theorem SlotEnv.matches_ofExtRegions (template st : VmState) (inputMask : ByteArray)
    (extRegions : Array MemRegion) (extMarks : Array ByteArray)
    (maxSteps maxForks : Nat) (rewriteBranches : Bool)
    (hpc : st.pc = template.pc)
    (hfr : st.frames = #[]) (htfr : template.frames = #[])
    (hregs : st.regs = template.regs) (hrwf : 11 ≤ template.regs.size)
    (hstack : st.mem.stack = template.mem.stack)
    (hheap : st.mem.heap = template.mem.heap)
    (hro : st.mem.rodata = template.mem.rodata)
    (hinp : RegionRel inputMask st.mem.input template.mem.input)
    (hextSz : st.mem.extRegions.size = extRegions.size)
    (hmkSz : extMarks.size = extRegions.size)
    (hext : ∀ i, i < extRegions.size →
      RegionRel (extMarks[i]!) (st.mem.extRegions[i]!) (extRegions[i]!)) :
    (SlotEnv.ofExtRegions template inputMask extRegions extMarks maxSteps maxForks rewriteBranches).Matches st := by
  unfold SlotEnv.Matches SlotEnv.ofExtRegions
  dsimp only
  refine ⟨hpc, ?_, ?_, ?_⟩
  · refine ⟨by rw [hfr, htfr], by rw [htfr]; rfl, fun i hi => by rw [htfr] at hi; exact absurd hi (Nat.not_lt_zero _)⟩
  · refine ⟨by rw [hregs], hrwf, by change 11 ≤ (Array.replicate 16 (0 : UInt8)).size; simp, fun r _ => by rw [hregs]⟩
  · refine ⟨?_, hinp, ?_, hro, hextSz, hmkSz, hext⟩
    · rw [hstack]; exact ⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩
    · rw [hheap]; exact ⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩

/-- **Per-slot specialization over direct-mapped `extRegions` accounts.** Every call `st` whose
    direct-mapped account subregions match the slot environment runs step-for-step identically on
    the specialized residual `(specialize M env P).prog` and on `P` at every compute-unit budget,
    preserving unmapped growth-gap faults and per-region read-only enforcement without flat-buffer
    copying. -/
theorem specializeProg_ext_sound (M : SysModel) (template : VmState) (inputMask : ByteArray)
    (extRegions : Array MemRegion) (extMarks : Array ByteArray)
    (maxSteps maxForks : Nat) (rewriteBranches : Bool) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hpc : st.pc = template.pc) (hfr : st.frames = #[]) (htfr : template.frames = #[])
    (hregs : st.regs = template.regs) (hrwf : 11 ≤ template.regs.size)
    (hstack : st.mem.stack = template.mem.stack) (hheap : st.mem.heap = template.mem.heap)
    (hro : st.mem.rodata = template.mem.rodata)
    (hinp : RegionRel inputMask st.mem.input template.mem.input)
    (hextSz : st.mem.extRegions.size = extRegions.size)
    (hmkSz : extMarks.size = extRegions.size)
    (hext : ∀ i, i < extRegions.size →
      RegionRel (extMarks[i]!) (st.mem.extRegions[i]!) (extRegions[i]!))
    (hland :
      let env := SlotEnv.ofExtRegions template inputMask extRegions extMarks maxSteps maxForks rewriteBranches
      (specialize M env P).Lands P sys st)
    (n : Nat) :
    let env := SlotEnv.ofExtRegions template inputMask extRegions extMarks maxSteps maxForks rewriteBranches
    OutcomeObsEq
      (packedSemantics.runFuel (specialize M env P).prog sys n st)
      (packedSemantics.runFuel P sys n st) :=
  specializeProg_sound M _ P sys hM hsys st
    (SlotEnv.matches_ofExtRegions template st inputMask extRegions extMarks maxSteps maxForks
      rewriteBranches hpc hfr htfr hregs hrwf hstack hheap hro hinp hextSz hmkSz hext)
    hland n

#trjitt_verify_axioms certifyStatic_sound
#trjitt_verify_axioms certified_sound
#trjitt_verify_axioms specializeProg_sound
#trjitt_verify_axioms envelope_confined
#trjitt_verify_axioms envelope_leaf
#trjitt_verify_axioms recertify_sound
#trjitt_verify_axioms resumeBase_run
#trjitt_verify_axioms budget_covers
#trjitt_verify_axioms specializeResume_sound
#trjitt_verify_axioms SlotEnv.matches_ofExtRegions
#trjitt_verify_axioms specializeProg_ext_sound

end Trjitt.Ir.SlotSpecialize
