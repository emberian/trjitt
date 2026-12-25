import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.FastFrontend
import Trjitt.Ir.SlotSpecJoin

/-!
# Certified residual programs (`Trjitt.Ir.SlotSpec`)

A *residual* `R` of a base program `B` has the same header (version, config, entry, leaders,
raw text) and differs only in packed slots. This file states what a residual must satisfy to
be exchangeable for `B` on every state that follows a frozen template, and proves it.

The certificate has an environment-independent part (`Certified`):
* every base slot is empty or the lift of its raw instruction;
* the residual is empty exactly where the base is;
* a *kept set* `S` is closed under the static successors of the base, and the residual equals
  the base on `S`; when `S` holds an indirect call it holds every landing point of the base but the
  entry pc, which must be one for the backends;

and a per-environment part (`certPrefix`): replaying the marker-tracking template prefix, the
residual slot at every visited pc acts like the base slot (identical, or a conditional branch
replaced by the jump it is known to take), and every path of the prefix ends inside `S`. The
prefix forks at branches on per-call data and its paths are merged where they meet again
(`JoinExplore`, `joinState`), so the certificate holds no record of it: replaying it is the
check. The replay also checks every system call it steps through against a predicate `obs`.

`certified_sim` then shows the residual and the base run in lockstep, with identical states,
from every state related to the template. If the kept set holds an indirect call, the premise is
that indirect calls made there enter landing points of the base (`KeptCallsLand`); otherwise there
is no premise. `certified_confined` shows that the run depends on the syscall handler only through
the calls `obs` and the kept set allow.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.Backend

/-! ## 1. Bounded universal checks -/

/-- `f i` holds for every `i < n` (tail-recursive, early exit). -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if f n then allBelow f n else false

theorem allBelow_spec (f : Nat → Bool) : ∀ n, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    rw [allBelow] at h
    split at h
    · rename_i hf
      by_cases hin : i = n
      · subst hin; exact hf
      · exact allBelow_spec f n h i (by omega)
    · cases h

/-- Membership in the kept set, with every out-of-range pc counted as kept (it halts). -/
@[inline] def inS (S : BitSet) (n x : Nat) : Bool := decide (n ≤ x) || S.test x

/-- Every return address of the call stack is kept. -/
def FramesIn (S : BitSet) (n : Nat) (fr : Array CallFrame) : Prop :=
  ∀ i, (h : i < fr.size) → inS S n fr[i].returnPc = true

/-- Static successors of a base slot stay in the kept set. For an indirect call this is its
    return address; its target is covered by `Certified.calls`. A system call that stops the program
    has none. -/
def succsOk (stops : UInt32 → Bool) (S : BitSet) (n pc : Nat) : IrOpView → Bool
  | .ja off => inS S n (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    inS S n (jumpTargetPc pc off) && inS S n (pc + 1)
  | .callImm tgt => inS S n tgt.toNat && inS S n (pc + 1)
  | .exit | .empty => true
  | .callSyscall h => stops h || inS S n (pc + 1)
  | .lddw _ _ => inS S n (pc + 2)
  | _ => inS S n (pc + 1)

/-! ## 2. The certificate -/

/-- Environment-independent certificate relating a base program `B`, a residual `R` and a kept
    set `S`. -/
structure Certified (stops : UInt32 → Bool) (B R : PackedIrProg) (S : BitSet) : Prop where
  hdr     : ProgHeaderEq R B
  canon   : ∀ pc, pc < B.numSlots → B.getSlot pc = .empty ∨
    ∃ i, decodeAtWithMode B.version B.rawText pc B.version.staticSyscalls = .ok i ∧
      B.getSlot pc = IrOpView.ofInsn i
  emp     : ∀ q, (R.getSlot q == .empty) = (B.getSlot q == .empty)
  same    : ∀ pc, pc < B.numSlots → S.test pc = true → R.getSlot pc = B.getSlot pc
  closed  : ∀ pc, pc < B.numSlots → S.test pc = true → succsOk stops S B.numSlots pc (B.getSlot pc) = true
  calls   : ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc = .callReg r →
    ∀ x, x < B.numSlots → B.isLeader x = true → x ≠ B.entryPc → S.test x = true

/-! ### Calls taken in one step -/

/-- From here on `B` runs in kept slots until a state of `Q`, unless it halts before. -/
inductive Through (B : PackedIrProg) (sys : SyscallHandler) (S : BitSet) (Q : PackedIrState → Prop) : PackedIrState → Prop where
  | here (s : PackedIrState) : Q s → Through B sys S Q s
  | step (s : PackedIrState) : s.coldMidBlock = false → S.test s.vm.pc = true →
      (∀ s', stepPackedIr B sys s = .cont s' → Through B sys S Q s') → Through B sys S Q s

/-- Every kept slot has its static successors in the kept set. -/
def Closed (stops : UInt32 → Bool) (B : PackedIrProg) (S : BitSet) : Prop :=
  ∀ pc, pc < B.numSlots → S.test pc = true → succsOk stops S B.numSlots pc (B.getSlot pc) = true

/-- A state that follows the template, in the packed slots. -/
def Tracks (t : VmState) (T : Marks) (s : PackedIrState) : Prop := PrefixRel T s.vm t ∧ s.coldMidBlock = false

/-- Internal calls whose whole effect is known. `step` answers at a template that stands at a call: the entry of the function, which has to be kept, the
    template behind the call, and where what is known leaves some calls out, a template inside the function for those. -/
structure CallTable (stops : UInt32 → Bool) (B : PackedIrProg) where
  step  : VmState → Marks → Option (Nat × PrefixState × Option PrefixState)
  call  : ∀ {t T r}, step t T = some r → ∃ g, B.getSlot t.pc = .callImm g
  sound : ∀ {S : BitSet}, Closed stops B S → ∀ {t : VmState} {T : Marks} {f : Nat} {y : PrefixState} {z : Option PrefixState}, step t T = some (f, y, z) → inS S B.numSlots f = true →
    ∀ (sys : SyscallHandler) (s : PackedIrState), Tracks t T s → ∀ s', stepOpView B sys (B.getSlot t.pc) s false = .cont s' →
      Through B sys S (Tracks y.t y.T) s' ∨ ∃ x, z = some x ∧ Tracks x.t x.T s'

/-- No call is taken in one step. -/
def CallTable.none {stops : UInt32 → Bool} {B : PackedIrProg} : CallTable stops B where
  step := fun _ _ => .none
  call := fun h => by cases h
  sound := fun _ _ _ _ _ _ h => by cases h

/-- A division by a register that is known to be zero: every call that comes here stops. -/
def trapsAt (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  match op with
  | .alu64Reg aop _ src => decide (aop = .div ∨ aop = .mod) && T.reg src == false && t.getReg src == 0
  | _ => false

theorem trapsAt_halts {B : PackedIrProg} {sys : SyscallHandler} {op : IrOpView} {s : PackedIrState} {t : VmState} {T : Marks} (h : trapsAt op t T = true) (hr : PrefixRel T s.vm t) :
    ∃ c vm, stepOpView B sys op s false = .halt c vm := by
  unfold trapsAt at h
  split at h
  · rename_i aop dst src
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src = 0 := (hr.regs.vals src h2).trans h3
    have hn : ∀ a, evalAlu64 B.version aop false a 0 = none := fun a => by rcases h1 with rfl | rfl <;> simp [evalAlu64]
    simp only [stepOpView, e, hn]
    exact ⟨_, _, rfl⟩
  · cases h

/-- The residual slot acts like the base slot on the template state: identical, or a
    conditional branch on unmarked operands replaced by the jump the template takes. -/
def opAgrees (B R : PackedIrProg) (t : VmState) (T : Marks) : Bool :=
  if R.getSlot t.pc = B.getSlot t.pc then true
  else
    match B.getSlot t.pc, R.getSlot t.pc with
    | .jcc64Imm c dst off imm, .ja off' =>
      T.reg dst == false &&
        decide (off' = if evalJcc64 c (t.getReg dst) (sext32To64 imm) then off else 0)
    | .jcc64Reg c dst src off, .ja off' =>
      T.reg dst == false && T.reg src == false &&
        decide (off' = if evalJcc64 c (t.getReg dst) (t.getReg src) then off else 0)
    | .jcc32Imm c dst off imm, .ja off' =>
      T.reg dst == false &&
        decide (off' = if evalJcc32 c (t.getReg dst) (sext32To64 imm) then off else 0)
    | .jcc32Reg c dst src off, .ja off' =>
      T.reg dst == false && T.reg src == false &&
        decide (off' = if evalJcc32 c (t.getReg dst) (t.getReg src) then off else 0)
    | _, _ => false

/-- Offset of a conditional branch. -/
def condOff : IrOpView → Option Int16
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => some off
  | _ => none

/-- Offset of a conditional branch on a marked operand. -/
def forkOff (T : Marks) : IrOpView → Option Int16
  | .jcc64Imm _ dst off _ | .jcc32Imm _ dst off _ => if T.reg dst then some off else none
  | .jcc64Reg _ dst src off | .jcc32Reg _ dst src off =>
    if T.reg dst || T.reg src then some off else none
  | _ => none

theorem forkOff_condOff {T : Marks} {op : IrOpView} {off : Int16} (h : forkOff T op = some off) :
    condOff op = some off := by
  cases op <;> simp only [forkOff] at h <;> first
    | (cases h; done)
    | (split at h
       · exact h
       · cases h)

def flowGraph (P : PackedIrProg) : JoinExplore.FlowGraph :=
  { size := P.numSlots, entry := P.entryPc, succs := fun pc => opSuccs pc (P.getSlot pc),
    callee := fun pc => match P.getSlot pc with | .callImm t => some t.toNat | _ => none,
    uses := fun pc => opUses (P.getSlot pc), defs := fun pc => opDefs (P.getSlot pc) }

/-! ### Loop heads

A loop whose exit depends on per-call data has no bound the evaluator knows. The state at its head is
recorded, widened by the states that come around the loop, and a path ends when it arrives in a state
a recorded one covers. Which heads are recorded and how they are widened only affects precision. -/

structure Heads where
  tb      : JoinExplore.Tables
  /-- Loop heads some branch on per-call data leaves. -/
  opened  : BitSet
  /-- Loop heads some branch on known data leaves. -/
  bounded : BitSet
  /-- Recorded states. -/
  states  : Array PrefixState := #[]
  /-- Their indices by pc. -/
  index   : Std.HashMap Nat (List Nat) := {}
  deriving Inhabited

def Heads.start (P : PackedIrProg) : Heads :=
  { tb := (JoinExplore.Tables.zero P.numSlots).addFunction (flowGraph P) P.entryPc
    opened := BitSet.empty P.numSlots, bounded := BitSet.empty P.numSlots }

/-- Every state related to `x` is related to `v`: merging `x` into `v` marks nothing new. -/
def covers (v x : PrefixState) : Bool :=
  match joinState v.t v.T x.t x.T with
  | none => false
  | some (_, T) => T.regs == v.T.regs && decide (T.fm = v.T.fm) && T.stack == v.T.stack && T.heap == v.T.heap &&
      T.input == v.T.input && T.ext == v.T.ext

theorem joinState_left {ta tb t : VmState} {Ta Tb T : Marks} (h : joinState ta Ta tb Tb = some (t, T)) :
    t = ta := by
  unfold joinState at h
  split at h
  · split at h
    · cases h
    · injection h with h; injection h with h _; exact h.symm
  · cases h

theorem covers_sound {v x : PrefixState} (h : covers v x = true) (s : VmState)
    (hr : PrefixRel x.T s x.t) : PrefixRel v.T s v.t := by
  unfold covers at h
  split at h
  · cases h
  rename_i t T hj
  have := (joinState_sound hj).2 s hr
  rw [joinState_left hj] at this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hT : T = v.T := by
    obtain ⟨a, b, c, d, e, f⟩ := T
    cases hv : v.T
    rw [hv] at h1 h2 h3 h4 h5 h6
    simp only at h1 h2 h3 h4 h5 h6
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl
  rwa [hT] at this

/-- States recorded at one head and call stack before widening is forced. -/
def headLimit : Nat := 48

/-- Arrival at a pc: covered by a recorded state (`none`), or go on, possibly from a wider state. -/
def Heads.arrive (h : Heads) (x : PrefixState) : Option (PrefixState × Heads) :=
  let pc := x.t.pc
  if !h.opened.test pc then some (x, h)
  else
    let same := (h.index.getD pc []).filter fun i =>
      let y := h.states[i]!
      y.t.frames.size == x.t.frames.size &&
        (List.range x.t.frames.size).all fun k => y.t.frames[k]!.returnPc == x.t.frames[k]!.returnPc
    if same.any fun i => decide (i < h.states.size) && covers h.states[i]! x then none
    else
      let y := match same with
        | [] => x
        | i :: _ =>
          let v := h.states[i]!
          let live := (JoinExplore.rd h.tb.live pc).toUInt16
          if same.length ≥ headLimit ||
              (!h.bounded.test pc && joinCost live v.t v.T x.t x.T 100 < 100) then
            match joinState x.t x.T v.t v.T with
            | some (t, T) => ⟨t, T⟩
            | none => x
          else x
      some (y, { h with states := h.states.push y,
                        index := h.index.insert pc (h.states.size :: h.index.getD pc []) })

/-- The place behind a call that is taken in one step. Where the function is followed as well (`z`), that way ends when it comes back: the state behind the call is recorded, and covers it. -/
def Heads.behind (h : Heads) (pc : Nat) (z : Option PrefixState) : Heads :=
  if z.isNone then h else { h with opened := h.opened.set pc }

theorem Heads.behind_states (h : Heads) (pc : Nat) (z : Option PrefixState) : (h.behind pc z).states = h.states := by unfold Heads.behind; split <;> rfl

/-- `opened` and `bounded` after a conditional branch at `pc` with successors `a` and `b`. -/
def Heads.leaves (h : Heads) (pc a b : Nat) (known : Bool) : Heads :=
  let around (p : Nat) := if p < h.tb.meets.size then JoinExplore.nest h.tb 64 (JoinExplore.rd h.tb.hdr p) [] else []
  let na := around a; let nb := around b
  (around pc).foldl (init := h) fun h k =>
    if na.contains k && nb.contains k then h
    else if known then { h with bounded := h.bounded.set k } else { h with opened := h.opened.set k }

/-- Follow the operation at `pc`: branches out of loops, and functions entered for the first time. -/
def Heads.note (h : Heads) (P : PackedIrProg) (op : IrOpView) (t : VmState) (known : Bool) : Heads :=
  match condOff op with
  | some off => h.leaves t.pc (jumpTargetPc t.pc off) (t.pc + 1) known
  | none =>
    match op with
    | .callImm tgt => { h with tb := h.tb.addFunction (flowGraph P) tgt.toNat }
    | .callReg r => { h with tb := h.tb.addFunction (flowGraph P) (callxTarget P (t.getReg r)) }
    | _ => h

theorem Heads.foldl_states (g : Heads → Nat → Heads) (hg : ∀ h k, (g h k).states = h.states) :
    ∀ (l : List Nat) (h : Heads), (l.foldl g h).states = h.states
  | [], _ => rfl
  | k :: l, h => by rw [List.foldl_cons, foldl_states g hg l, hg]

theorem Heads.note_states (h : Heads) (P : PackedIrProg) (op : IrOpView) (t : VmState) (known : Bool) :
    (h.note P op t known).states = h.states := by
  unfold Heads.note
  split
  · unfold Heads.leaves
    refine Heads.foldl_states _ (fun h k => ?_) _ _
    repeat' split
    all_goals rfl
  · split <;> rfl

/-- What an arrival establishes. -/
theorem Heads.arrive_spec (h : Heads) (x : PrefixState) :
    (h.arrive x = none → ∃ v ∈ h.states, covers v x = true) ∧
    ∀ y h', h.arrive x = some (y, h') →
      (∀ s, PrefixRel x.T s x.t → PrefixRel y.T s y.t) ∧
      ((y = x ∧ h' = h) ∨ h'.states = h.states.push y) := by
  unfold Heads.arrive
  dsimp only
  split
  · refine ⟨fun h => (by cases h), fun y h' he => ?_⟩
    injection he with he; injection he with h1 h2; subst h1; subst h2
    exact ⟨fun _ hr => hr, Or.inl ⟨rfl, rfl⟩⟩
  split
  · rename_i hany
    refine ⟨fun _ => ?_, fun y h' he => (by cases he)⟩
    rw [List.any_eq_true] at hany
    obtain ⟨i, _, hi⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨h.states[i]!, ?_, hi.2⟩
    rw [getElem!_pos h.states i hi.1]
    exact Array.getElem_mem hi.1
  · refine ⟨fun h => (by cases h), fun y h' he => ?_⟩
    injection he with he; injection he with h1 h2; subst h2
    refine ⟨?_, Or.inr (by rw [← h1])⟩
    rw [← h1]
    split
    · exact fun _ hr => hr
    · split
      · split
        · rename_i hj; exact (joinState_sound hj).1
        · exact fun _ hr => hr
      · exact fun _ hr => hr

/-- Limits on template steps and on forks. -/
structure PrefixLimits where
  steps : Nat
  forks : Nat

/-- What is left of the limits on template steps and on forks, and the recorded loop heads. -/
structure PrefixBudget where
  steps : Nat
  forks : Nat
  heads : Heads
  deriving Inhabited

/-- When prefix paths are merged. Only precision depends on it. -/
def prefixPolicy : JoinExplore.Policy := { soft := 4, hard := 32 }

/-- Merges of a prefix exploration: `joinState`, whatever the accumulator. -/
def prefixMachine {α ε : Type} (P : PackedIrProg) (step : PrefixState → α → Except ε (JoinExplore.Out PrefixState × α))
    (outOfFuel : PrefixState → ε) : JoinExplore.Machine PrefixState α ε :=
  { graph := flowGraph P
    pc := fun x => x.t.pc
    depth := fun x => x.t.frames.size
    sites := fun x => x.t.frames.toList.map (·.returnPc - 1)
    step
    join := fun x y => (joinState x.t x.T y.t y.T).map fun p => ⟨p.1, p.2⟩
    score := fun live x y lim => joinCost live x.t x.T y.t y.T lim
    joined := id
    outOfFuel }

/-- What a certificate checks at a system call the prefix steps through: the hash, the template
    state the handler would receive, and its marks. -/
abbrev SysObs := UInt32 → VmState → Marks → Bool

/-- `obs` at a slot. -/
def obsOk (obs : SysObs) (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  match op with
  | .callSyscall h => obs h { t with pc := t.pc + 1 } T
  | _ => true

/-- A system call that stops the program. -/
def stopsAt (M : SysModel) : IrOpView → Bool
  | .callSyscall h => M.stops h
  | _ => false

/-- One checked template step. A path ends at a system call that stops the program. It also ends where the evaluator refuses to step or a limit is
    reached, and must then be at a kept pc with a kept call stack. At a branch on per-call data
    the slot must be unmodified; both arms continue from the template with only the pc changed,
    which is sound because the relation to an actual state ignores marked values. -/
def certStep (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (x : PrefixState) (b : PrefixBudget) :
    Except Unit (JoinExplore.Out PrefixState × PrefixBudget) :=
  match b with
  | ⟨steps, forks, heads⟩ =>
  match heads.arrive x with
  | none => .ok (.done, ⟨steps, forks, heads⟩)
  | some (⟨t, T⟩, heads) =>
    let pc := t.pc
    let fr := t.frames
    let leaf : Except Unit (JoinExplore.Out PrefixState × PrefixBudget) :=
      if inS S B.numSlots pc && fr.all (fun f => inS S B.numSlots f.returnPc) then
        .ok (.done, ⟨steps, forks, heads⟩)
      else .error ()
    if ¬ pc < B.numSlots ∨ steps = 0 then leaf
    else
      let op := B.getSlot pc
      match forkOff T op with
      | some off =>
        if forks = 0 then leaf
        else if R.getSlot pc = op then
          .ok (.two ⟨{ t with pc := jumpTargetPc pc off }, T⟩ ⟨{ t with pc := pc + 1 }, T⟩,
            ⟨steps - 1, forks - 1, heads.note B op t false⟩)
        else .error ()
      | none =>
        match C.step t T with
        | some (f, y, z) =>
          if inS S B.numSlots f && decide (R.getSlot pc = op) then
            .ok (match z with | none => .one y | some x => .two y x, ⟨steps - 1, forks, heads.behind (pc + 1) z⟩)
          else .error ()
        | none =>
        if trapsAt op t T && decide (R.getSlot pc = op) then .ok (.done, ⟨steps, forks, heads⟩) else
        if stopsAt M op && decide (R.getSlot pc = op) && obsOk obs op t T
        then .ok (.done, ⟨steps, forks, heads⟩) else
        let ag := opAgrees B R t T && obsOk obs op t T
        let heads' := heads.note B op t true
        match cstepOp M B op t T with
        | none => leaf
        | some (t', T') => if ag then .ok (.one ⟨t', T'⟩, ⟨steps - 1, forks, heads'⟩) else .error ()

/-- Explorer fuel for `steps` template steps: each step may be followed by joins and switches. -/
def prefixFuel (steps : Nat) : Nat := 64 * steps + 64

/-- Replay the template prefix, checking the residual at every visited pc. -/
def certPrefix (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (lim : PrefixLimits)
    (t : VmState) (T : Marks) : Bool :=
  match JoinExplore.explore (prefixMachine B (certStep M obs B R C S) (fun _ => ())) prefixPolicy
      (prefixFuel lim.steps) ⟨t, T⟩ ⟨lim.steps, lim.forks, Heads.start B⟩ with
  | .ok _ => true
  | .error _ => false

/-- The property `certPrefix` establishes: from `(t, T)` the residual follows the base along
    every path, up to a kept pc, a call that stops the program, or a state of `V`. `widen` moves to a
    template that covers more states. `V` holds the recorded loop heads; `PreHead` says for each that
    the residual follows the base from there too, so a run may pass through `V` any number of times. -/
inductive Pre (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (V : PrefixState → Prop) :
    VmState → Marks → Prop where
  | leaf (t : VmState) (T : Marks) :
      inS S B.numSlots t.pc = true →
      t.frames.all (fun f => inS S B.numSlots f.returnPc) = true → Pre M obs B R C S V t T
  | step (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) :
      t.pc < B.numSlots → opAgrees B R t T = true → obsOk obs (B.getSlot t.pc) t T = true →
      cstepOp M B (B.getSlot t.pc) t T = some (t', T') → Pre M obs B R C S V t' T' → Pre M obs B R C S V t T
  | stop (t : VmState) (T : Marks) :
      t.pc < B.numSlots → stopsAt M (B.getSlot t.pc) = true → R.getSlot t.pc = B.getSlot t.pc →
      obsOk obs (B.getSlot t.pc) t T = true → Pre M obs B R C S V t T
  | call (t : VmState) (T : Marks) (f : Nat) (y : PrefixState) (z : Option PrefixState) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc → C.step t T = some (f, y, z) → inS S B.numSlots f = true →
      Pre M obs B R C S V y.t y.T → (∀ x, z = some x → Pre M obs B R C S V x.t x.T) → Pre M obs B R C S V t T
  | trap (t : VmState) (T : Marks) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc → trapsAt (B.getSlot t.pc) t T = true → Pre M obs B R C S V t T
  | fork (t : VmState) (T : Marks) (off : Int16) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc →
      condOff (B.getSlot t.pc) = some off →
      Pre M obs B R C S V { t with pc := jumpTargetPc t.pc off } T →
      Pre M obs B R C S V { t with pc := t.pc + 1 } T → Pre M obs B R C S V t T
  | widen (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) :
      (∀ s, PrefixRel T s t → PrefixRel T' s t') → Pre M obs B R C S V t' T' → Pre M obs B R C S V t T
  | back (t : VmState) (T : Marks) (v : PrefixState) :
      V v → (∀ s, PrefixRel T s t → PrefixRel v.T s v.t) → Pre M obs B R C S V t T

/-- `Pre` at a template that ends, steps or forks. -/
inductive PreHead (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (V : PrefixState → Prop) :
    VmState → Marks → Prop where
  | leaf (t : VmState) (T : Marks) :
      inS S B.numSlots t.pc = true →
      t.frames.all (fun f => inS S B.numSlots f.returnPc) = true → PreHead M obs B R C S V t T
  | step (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) :
      t.pc < B.numSlots → opAgrees B R t T = true → obsOk obs (B.getSlot t.pc) t T = true →
      cstepOp M B (B.getSlot t.pc) t T = some (t', T') → Pre M obs B R C S V t' T' → PreHead M obs B R C S V t T
  | stop (t : VmState) (T : Marks) :
      t.pc < B.numSlots → stopsAt M (B.getSlot t.pc) = true → R.getSlot t.pc = B.getSlot t.pc →
      obsOk obs (B.getSlot t.pc) t T = true → PreHead M obs B R C S V t T
  | call (t : VmState) (T : Marks) (f : Nat) (y : PrefixState) (z : Option PrefixState) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc → C.step t T = some (f, y, z) → inS S B.numSlots f = true →
      Pre M obs B R C S V y.t y.T → (∀ x, z = some x → Pre M obs B R C S V x.t x.T) → PreHead M obs B R C S V t T
  | trap (t : VmState) (T : Marks) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc → trapsAt (B.getSlot t.pc) t T = true → PreHead M obs B R C S V t T
  | fork (t : VmState) (T : Marks) (off : Int16) :
      t.pc < B.numSlots → R.getSlot t.pc = B.getSlot t.pc →
      condOff (B.getSlot t.pc) = some off →
      Pre M obs B R C S V { t with pc := jumpTargetPc t.pc off } T →
      Pre M obs B R C S V { t with pc := t.pc + 1 } T → PreHead M obs B R C S V t T

/-- A state covered by a template of a certified prefix is covered by one that ends, steps or
    forks. -/
theorem Pre.head {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet} {V : PrefixState → Prop}
    (hV : ∀ v, V v → PreHead M obs B R C S V v.t v.T) {t : VmState} {T : Marks}
    (h : Pre M obs B R C S V t T) : ∀ {s : VmState}, PrefixRel T s t →
    ∃ t' T', PreHead M obs B R C S V t' T' ∧ PrefixRel T' s t' := by
  induction h with
  | leaf t T h1 h2 => exact fun hr => ⟨t, T, .leaf t T h1 h2, hr⟩
  | step t T t' T' h1 h2 h3 h4 h5 _ => exact fun hr => ⟨t, T, .step t T t' T' h1 h2 h3 h4 h5, hr⟩
  | stop t T h1 h2 h3 h4 => exact fun hr => ⟨t, T, .stop t T h1 h2 h3 h4, hr⟩
  | call t T f y z h1 h2 h3 h4 h5 h6 _ _ => exact fun hr => ⟨t, T, .call t T f y z h1 h2 h3 h4 h5 h6, hr⟩
  | trap t T h1 h2 h3 => exact fun hr => ⟨t, T, .trap t T h1 h2 h3, hr⟩
  | fork t T off h1 h2 h3 h4 h5 _ _ => exact fun hr => ⟨t, T, .fork t T off h1 h2 h3 h4 h5, hr⟩
  | widen t T t' T' hw _ ih => exact fun hr => ih (hw _ hr)
  | back t T v hv hw => exact fun hr => ⟨v.t, v.T, hV v hv, hw _ hr⟩

theorem PreHead.pre {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V : PrefixState → Prop} {t : VmState} {T : Marks} (h : PreHead M obs B R C S V t T) :
    Pre M obs B R C S V t T := by
  cases h with
  | leaf h1 h2 => exact .leaf t T h1 h2
  | step t' T' h1 h2 h3 h4 h5 => exact .step t T t' T' h1 h2 h3 h4 h5
  | stop h1 h2 h3 h4 => exact .stop t T h1 h2 h3 h4
  | call f y z h1 h2 h3 h4 h5 h6 => exact .call t T f y z h1 h2 h3 h4 h5 h6
  | trap h1 h2 h3 => exact .trap t T h1 h2 h3
  | fork off h1 h2 h3 h4 h5 => exact .fork t T off h1 h2 h3 h4 h5

theorem Pre.mono {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V W : PrefixState → Prop} (hVW : ∀ v, V v → W v) {t : VmState} {T : Marks}
    (h : Pre M obs B R C S V t T) : Pre M obs B R C S W t T := by
  induction h with
  | leaf t T h1 h2 => exact .leaf t T h1 h2
  | step t T t' T' h1 h2 h3 h4 _ ih => exact .step t T t' T' h1 h2 h3 h4 ih
  | stop t T h1 h2 h3 h4 => exact .stop t T h1 h2 h3 h4
  | call t T f y z h1 h2 h3 h4 _ _ ih ih2 => exact .call t T f y z h1 h2 h3 h4 ih ih2
  | trap t T h1 h2 h3 => exact .trap t T h1 h2 h3
  | fork t T off h1 h2 h3 _ _ ih1 ih2 => exact .fork t T off h1 h2 h3 ih1 ih2
  | widen t T t' T' hw _ ih => exact .widen t T t' T' hw ih
  | back t T v hv hw => exact .back t T v (hVW v hv) hw

theorem PreHead.mono {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V W : PrefixState → Prop} (hVW : ∀ v, V v → W v) {t : VmState} {T : Marks}
    (h : PreHead M obs B R C S V t T) : PreHead M obs B R C S W t T := by
  cases h with
  | leaf h1 h2 => exact .leaf t T h1 h2
  | step t' T' h1 h2 h3 h4 h5 => exact .step t T t' T' h1 h2 h3 h4 (h5.mono hVW)
  | stop h1 h2 h3 h4 => exact .stop t T h1 h2 h3 h4
  | call f y z h1 h2 h3 h4 h5 h6 => exact .call t T f y z h1 h2 h3 h4 (h5.mono hVW) fun x hx => (h6 x hx).mono hVW
  | trap h1 h2 h3 => exact .trap t T h1 h2 h3
  | fork off h1 h2 h3 h4 h5 => exact .fork t T off h1 h2 h3 (h4.mono hVW) (h5.mono hVW)

/-- The recorded states of `b`. -/
def PrefixBudget.recorded (b : PrefixBudget) : PrefixState → Prop := fun v => v ∈ b.heads.states

/-- `r` was reached from `a`: it keeps the states `a` recorded, and from every other state it recorded
    the residual follows the base. -/
def Grown (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (a r : PrefixBudget) : Prop :=
  (∀ v, a.recorded v → r.recorded v) ∧
  ∀ v, r.recorded v → a.recorded v ∨ PreHead M obs B R C S r.recorded v.t v.T

theorem Grown.refl (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (a : PrefixBudget) :
    Grown M obs B R C S a a := ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem Grown.trans {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {a b c : PrefixBudget} (h1 : Grown M obs B R C S a b) (h2 : Grown M obs B R C S b c) :
    Grown M obs B R C S a c := by
  refine ⟨fun v h => h2.1 v (h1.1 v h), fun v h => ?_⟩
  rcases h2.2 v h with h | h
  · rcases h1.2 v h with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono h2.1)
  · exact Or.inr h

/-- One step of the certificate, seen from its result `r`. -/
theorem certStep_pre (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (x : PrefixState)
    (b b' : PrefixBudget) (o : JoinExplore.Out PrefixState) (h : certStep M obs B R C S x b = .ok (o, b'))
    (r : PrefixBudget) (hr : Grown M obs B R C S b' r)
    (hs : ∀ y ∈ o.succs, Pre M obs B R C S r.recorded y.t y.T) :
    Grown M obs B R C S b r ∧ Pre M obs B R C S r.recorded x.t x.T := by
  obtain ⟨steps, forks, heads⟩ := b
  obtain ⟨hnone, hsome⟩ := heads.arrive_spec x
  simp only [certStep] at h
  split at h
  · rename_i hn
    injection h with h; injection h with h1 h2; subst h1; subst h2
    obtain ⟨v, hv, hc⟩ := hnone hn
    exact ⟨hr, .back _ _ v (hr.1 v hv) (covers_sound hc)⟩
  rename_i t T heads' ha
  obtain ⟨hw, hrec⟩ := hsome _ _ ha
  -- It is enough to follow the base from the state the step starts in.
  have key : b'.heads.states = heads'.states → PreHead M obs B R C S r.recorded t T →
      Grown M obs B R C S ⟨steps, forks, heads⟩ r ∧ Pre M obs B R C S r.recorded x.t x.T := by
    intro hst hp
    refine ⟨?_, .widen _ _ _ _ hw hp.pre⟩
    rcases hrec with ⟨_, h2⟩ | h2
    · subst h2
      refine ⟨fun v hv => hr.1 v (by unfold PrefixBudget.recorded; rw [hst]; exact hv), fun v hv => ?_⟩
      rcases hr.2 v hv with h | h
      · unfold PrefixBudget.recorded at h; rw [hst] at h; exact Or.inl h
      · exact Or.inr h
    · refine ⟨fun v hv => hr.1 v ?_, fun v hv => ?_⟩
      · unfold PrefixBudget.recorded; rw [hst, h2]; exact Array.mem_push_of_mem _ hv
      · rcases hr.2 v hv with h | h
        · unfold PrefixBudget.recorded at h; rw [hst, h2, Array.mem_push] at h
          rcases h with h | h
          · exact Or.inl h
          · subst h; exact Or.inr hp
        · exact Or.inr h
  have hleaf : (if inS S B.numSlots t.pc && t.frames.all (fun f => inS S B.numSlots f.returnPc)
        then (.ok (.done, ⟨steps, forks, heads'⟩) : Except Unit (JoinExplore.Out PrefixState × PrefixBudget))
        else .error ()) = .ok (o, b') →
      Grown M obs B R C S ⟨steps, forks, heads⟩ r ∧ Pre M obs B R C S r.recorded x.t x.T := by
    intro h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      injection h with h; injection h with _ h2
      exact key (by rw [← h2]) (.leaf t T hc.1 hc.2)
    · cases h
  split at h
  · exact hleaf h
  rename_i hg
  simp only [not_or, Decidable.not_not] at hg
  split at h
  · rename_i off hoff
    split at h
    · exact hleaf h
    · split at h
      · rename_i hsame
        injection h with h; injection h with h1 h2; subst h1
        exact key (by rw [← h2]; exact heads'.note_states _ _ _ _)
          (.fork t T off hg.1 hsame (forkOff_condOff hoff) (hs _ List.mem_cons_self)
            (hs _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · cases h
  · split at h
    · rename_i hcall
      split at h
      · rename_i hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        injection h with h; injection h with h1 h2; subst h1
        refine key (by rw [← h2]; exact heads'.behind_states _ _) (.call t T _ _ _ hg.1 hk.2 hcall hk.1 (hs _ ?_) fun x hx => hs _ ?_)
        · split <;> exact List.mem_cons_self
        · subst hx; exact List.mem_cons_of_mem _ List.mem_cons_self
      · cases h
    split at h
    · rename_i htr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htr
      injection h with h; injection h with _ h2
      exact key (by rw [← h2]) (.trap t T hg.1 htr.2 htr.1)
    split at h
    · rename_i hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      injection h with h; injection h with _ h2
      exact key (by rw [← h2]) (.stop t T hg.1 hst.1.1 hst.1.2 hst.2)
    split at h
    · exact hleaf h
    · rename_i t' T' hstep
      split at h
      · rename_i hag
        injection h with h; injection h with h1 h2; subst h1
        rw [Bool.and_eq_true] at hag
        exact key (by rw [← h2]; exact heads'.note_states _ _ _ _)
          (.step t T t' T' hg.1 hag.1 hag.2 hstep (hs _ List.mem_cons_self))
      · cases h

theorem certPrefix_pre (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (lim : PrefixLimits)
    (t : VmState) (T : Marks) (h : certPrefix M obs B R C S lim t T = true) :
    ∃ V, Pre M obs B R C S V t T ∧ ∀ v, V v → PreHead M obs B R C S V v.t v.T := by
  unfold certPrefix at h
  split at h
  rotate_left
  · cases h
  rename_i r hr
  obtain ⟨g1, g2⟩ := JoinExplore.explore_good' _ prefixPolicy (Grown M obs B R C S)
    (fun r (x : PrefixState) => Pre M obs B R C S r.recorded x.t x.T) (Grown.refl M obs B R C S)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun a => Grown.refl M obs B R C S a)
    (fun x a o a' hs r hr hg => certStep_pre M obs B R C S x a a' o hs r hr hg) (by
      intro x y z hj r hz
      simp only [prefixMachine, Option.map_eq_some_iff] at hj
      obtain ⟨⟨t', T'⟩, hj, rfl⟩ := hj
      obtain ⟨h1, h2⟩ := joinState_sound hj
      exact ⟨.widen _ _ _ _ h1 hz, .widen _ _ _ _ h2 hz⟩) _ ⟨t, T⟩ _ r hr
  refine ⟨r.recorded, g2, fun v hv => (g1.2 v hv).resolve_left ?_⟩
  intro h0
  have h0 : v ∈ (#[] : Array PrefixState) := h0
  cases h0 with
  | mk h0 => cases h0

/-- A conditional branch steps to one of its two successors and changes nothing else. -/
theorem fork_step (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) (s : PackedIrState)
    (off : Int16) (h : condOff op = some off) :
    ∃ b : Bool, stepOpView P sys op s false = .cont (PackedIrState.clearWins
      { ({ s.vm with cu := s.vm.cu - 1 } : VmState) with
        pc := if b then jumpTargetPc s.vm.pc off else s.vm.pc + 1 } false) := by
  cases op <;> simp only [condOff] at h <;>
    first
      | (cases h; exact ⟨_, rfl⟩)
      | cases h

theorem condOff_not_macro (op : IrOpView) (off : Int16) (h : condOff op = some off) :
    ¬ ∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  cases h

/-! ## 3. Step lemmas over lifted instructions -/

theorem jumpTargetPc_zero (pc : Nat) : jumpTargetPc pc 0 = pc + 1 := by
  simp [jumpTargetPc]

theorem ofInsn_not_macro (i : Insn) :
    ¬ ∃ kind sp ct ca r0 r1 r2 r3 a0 a1,
      IrOpView.ofInsn i = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  cases i <;> cases h

/-- A lifted instruction steps to `.cont` or `.halt` only. -/
theorem stepOpView_ofInsn_noSpan (B : PackedIrProg) (sys : SyscallHandler) (i : Insn)
    (s : PackedIrState) (c : Bool) :
    (∀ e s' sv, stepOpView B sys (.ofInsn i) s c ≠ .contSpan e s' sv) ∧
    (∀ e code vm sv, stepOpView B sys (.ofInsn i) s c ≠ .haltSpan e code vm sv) := by
  cases i <;> simp only [stepOpView, IrOpView.ofInsn] <;>
    (refine ⟨fun e s' sv => ?_, fun e code vm sv => ?_⟩) <;>
    (repeat' split) <;> exact fun h => by cases h

theorem framesIn_push {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr)
    (f : CallFrame) (hf : inS S n f.returnPc = true) : FramesIn S n (fr.push f) := by
  intro i hi
  rw [Array.getElem_push]
  split
  · exact h i _
  · exact hf

theorem framesIn_pop {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr) :
    FramesIn S n fr.pop := by
  intro i hi
  rw [Array.getElem_pop]
  exact h i (by simp only [Array.size_pop] at hi; omega)

theorem framesIn_back {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr)
    (hsz : fr.size > 0) : inS S n fr.back!.returnPc = true := by
  have hb : fr.back! = fr[fr.size - 1]'(by omega) := by
    simp only [Array.back!]
    exact getElem!_pos fr (fr.size - 1) (by omega)
  rw [hb]
  exact h _ _

/-- A warm lifted step from a kept pc with a kept call stack stays warm inside the kept set, or
    is an indirect call: it then pushes a kept return address and is warm at a landing point. -/
theorem stepOpView_ofInsn_kept (stops : UInt32 → Bool) (B : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (hstop : ∀ h s s', stops h = true → sys h s ≠ .cont s')
    (S : BitSet) (i : Insn) (s s' : PackedIrState) (hwf : RegsWf s.vm)
    (hsucc : succsOk stops S B.numSlots s.vm.pc (.ofInsn i) = true)
    (hfr : FramesIn S B.numSlots s.vm.frames)
    (h : stepOpView B sys (.ofInsn i) s false = .cont s') :
    (∃ r, i = Insn.callReg r ∧ s'.coldMidBlock = (!B.isLeader s'.vm.pc) ∧
        s'.vm.pc = callxTarget B (s.vm.getReg r) ∧ ¬ s.vm.getReg r < B.cfg.textVaddr ∧
        s'.vm.pc < B.numSlots ∧ FramesIn S B.numSlots s'.vm.frames) ∨
      (s'.coldMidBlock = false ∧ inS S B.numSlots s'.vm.pc = true ∧
        FramesIn S B.numSlots s'.vm.frames) := by
  cases i with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact Or.inr ⟨rfl, hsucc, hfr⟩
  | endian _ _ | lddw _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    exact Or.inr ⟨rfl, hsucc, hfr⟩
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact Or.inr ⟨rfl, hsucc, hfr⟩
  | ja off =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    exact Or.inr ⟨rfl, hsucc, hfr⟩
  | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    simp only [succsOk, IrOpView.ofInsn, Bool.and_eq_true] at hsucc
    refine Or.inr ⟨rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | callImm tgt =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · injection h with h; subst h
        simp only [succsOk, IrOpView.ofInsn, Bool.and_eq_true] at hsucc
        exact Or.inr ⟨rfl, hsucc.1, framesIn_push hfr _ hsucc.2⟩
  | callSyscall hash =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · rename_i vm' hs
      injection h with h; subst h
      obtain ⟨_, hpc, hfrm⟩ := hsys hash _ vm' (by exact hwf) hs
      simp only [succsOk, IrOpView.ofInsn, Bool.or_eq_true] at hsucc
      replace hsucc := hsucc.resolve_left (fun hh => hstop hash _ vm' hh hs)
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · show inS S B.numSlots vm'.pc = true
        rw [hpc]; exact hsucc
      · show FramesIn S B.numSlots vm'.frames
        rw [hfrm]; exact hfr
    · cases h
  | callReg r =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hlo hhi
          injection h with h; subst h
          exact Or.inl ⟨r, rfl, rfl, rfl, hlo, Nat.lt_of_not_ge hhi, framesIn_push hfr _ hsucc⟩
  | exit =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · rename_i hsz
      injection h with h; subst h
      exact Or.inr ⟨rfl, framesIn_back hfr hsz, framesIn_pop hfr⟩
    · cases h

/-- Where `opAgrees` holds, the residual slot and the base slot take the same step from every
    state related to the template. -/
theorem opAgrees_step (stops : UInt32 → Bool) (B R : PackedIrProg) (S : BitSet) (hc : Certified stops B R S)
    (sys : SyscallHandler) (s : PackedIrState) (t : VmState) (T : Marks)
    (hrel : PrefixRel T s.vm t) (hlt : t.pc < B.numSlots) (hag : opAgrees B R t T = true) :
    stepOpView R sys (R.getSlot s.vm.pc) s false = stepOpView B sys (B.getSlot s.vm.pc) s false := by
  have hpc := hrel.pc
  rw [hpc]
  unfold opAgrees at hag
  split at hag
  · rename_i heq
    rw [heq]
    refine stepOpView_congr_prog R B sys _ s false hc.hdr hc.emp ?_
    intro hm
    rcases hc.canon t.pc hlt with he | ⟨i, _, hi⟩
    · rw [he] at hm; obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hm; cases h
    · rw [hi] at hm; exact absurd hm (ofInsn_not_macro i)
  · have hL : ∀ x, R.isLeader x = B.isLeader x := hc.hdr.isLeader_eq
    split at hag
    · rename_i c dst off imm off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨hd, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1)]
      cases hcnd : evalJcc64 c (t.getReg dst) (sext32To64 imm) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst src off off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨⟨hd, hs⟩, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1),
        hrel.getReg_eq src hs (s.vm.cu - 1)]
      cases hcnd : evalJcc64 c (t.getReg dst) (t.getReg src) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst off imm off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨hd, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1)]
      cases hcnd : evalJcc32 c (t.getReg dst) (sext32To64 imm) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst src off off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨⟨hd, hs⟩, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1),
        hrel.getReg_eq src hs (s.vm.cu - 1)]
      cases hcnd : evalJcc32 c (t.getReg dst) (t.getReg src) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · cases hag

/-! ## 4. The lockstep invariant -/

/-- Indirect calls made in the kept set enter landing points of `B` other than its entry pc: whenever
    the run of `B` stands at a kept indirect call to a slot of the program, that slot is one. -/
def KeptCallsLand (B : PackedIrProg) (S : BitSet) (sys : SyscallHandler) (init : PackedIrState) :
    Prop :=
  ∀ n vm, packedSemantics.runState B sys n init = .halt .outOfCompute vm →
    vm.pc < B.numSlots → S.test vm.pc = true → ∀ r, B.getSlot vm.pc = .callReg r → ¬ vm.getReg r < B.cfg.textVaddr →
      callxTarget B (vm.getReg r) < B.numSlots →
        B.isLeader (callxTarget B (vm.getReg r)) = true ∧ callxTarget B (vm.getReg r) ≠ B.entryPc

/-- What holds of every state of the run: it is `n` steps from `init`, it stays in the packed
    slots, and it is still following the template prefix, or inside the kept set, or inside a call that the
    certificate takes in one step. -/
structure Inv (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet) (V : PrefixState → Prop)
    (sys : SyscallHandler) (init s : PackedIrState) : Prop where
  wf    : RegsWf s.vm
  warm  : s.coldMidBlock = false
  trace : ∃ n, ∀ m, packedSemantics.runState B sys (n + m) init = packedSemantics.runState B sys m s
  phase :
    (∃ t T, Pre M obs B R C S V t T ∧ PrefixRel T s.vm t) ∨
    (inS S B.numSlots s.vm.pc = true ∧ FramesIn S B.numSlots s.vm.frames) ∨
    -- inside a call that the certificate takes in one step
    (∃ t T, Pre M obs B R C S V t T ∧ Through B sys S (Tracks t T) s)

theorem runState_succ_cont (B : PackedIrProg) (sys : SyscallHandler) (m : Nat)
    (s s' : PackedIrState) (h : stepPackedIr B sys s = .cont s') :
    packedSemantics.runState B sys (m + 1) s = packedSemantics.runState B sys m s' := by
  simp only [PackedSemantics.runState, packedSemantics, h]

theorem Inv.trace_next {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V : PrefixState → Prop} {sys : SyscallHandler} {init s : PackedIrState} (h : Inv M obs B R C S V sys init s)
    (s' : PackedIrState) (hs : stepPackedIr B sys s = .cont s') :
    ∃ n, ∀ m, packedSemantics.runState B sys (n + m) init =
      packedSemantics.runState B sys m s' := by
  obtain ⟨n, hn⟩ := h.trace
  refine ⟨n + 1, fun m => ?_⟩
  rw [show n + 1 + m = n + (m + 1) by omega, hn (m + 1), runState_succ_cont B sys m s s' hs]

/-- The run stands at `s` when its fuel ends there. -/
theorem Inv.stands {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V : PrefixState → Prop} {sys : SyscallHandler} {init s : PackedIrState} (h : Inv M obs B R C S V sys init s) :
    ∃ n, packedSemantics.runState B sys n init = .halt .outOfCompute s.vm := by
  obtain ⟨n, hn⟩ := h.trace
  refine ⟨n, (hn 0).trans ?_⟩
  simp only [PackedSemantics.runState]

theorem framesIn_of_all {S : BitSet} {n : Nat} {fr : Array CallFrame}
    (h : fr.all (fun f => inS S n f.returnPc) = true) : FramesIn S n fr := by
  intro i hi
  rw [Array.all_eq_true] at h
  exact h i hi

theorem framesIn_of_rel {S : BitSet} {n : Nat} {fm : Array FMark} {sf tf : Array CallFrame}
    (hr : FramesRel fm sf tf) (h : tf.all (fun f => inS S n f.returnPc) = true) :
    FramesIn S n sf := by
  intro i hi
  have hi' : i < tf.size := by rw [← hr.size]; exact hi
  have hret := (hr.rel i hi').ret
  rw [getElem!_pos sf i hi, getElem!_pos tf i hi'] at hret
  rw [hret]
  exact framesIn_of_all h i hi'

theorem inS_test {S : BitSet} {n pc : Nat} (h : inS S n pc = true) (hlt : pc < n) :
    S.test pc = true := by
  simp only [inS, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

/-- A warm state in range steps by its packed slot. -/
theorem step_warm (B : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState)
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < B.numSlots) (hw : s.coldMidBlock = false) :
    stepPackedIr B sys s =
      stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
  have hge : ¬ s.vm.pc ≥ B.numSlots := Nat.not_le.mpr hlt
  have hcoldb : (s.coldMidBlock && !B.isLeader s.vm.pc) = false := by rw [hw]; rfl
  simp only [stepPackedIr, hcu, hge, hcoldb, ↓reduceIte, Bool.false_eq_true]

/-- **One lockstep step.** From a state satisfying the invariant, the residual and the base
    take the same step, and a continuing step re-establishes the invariant. -/
theorem certified_step (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet)
    (V : PrefixState → Prop) (hV : ∀ v, V v → PreHead M obs B R C S V v.t v.T)
    (hc : Certified M.stops B R S) (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys)
    (init : PackedIrState) (hland : KeptCallsLand B S sys init) (s : PackedIrState)
    (hinv : Inv M obs B R C S V sys init s) :
    StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys init s1)
      (stepPackedIr R sys s) (stepPackedIr B sys s) := by
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s.vm.pc < B.numSlots
  rotate_left
  · simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, Nat.le_of_not_gt hlt, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  have hR := step_warm R sys s hcu (by rw [hc.hdr.numSlots_eq]; exact hlt) hinv.warm
  have hB := step_warm B sys s hcu hlt hinv.warm
  have hkept : inS S B.numSlots s.vm.pc = true → FramesIn S B.numSlots s.vm.frames →
      StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys init s1)
        (stepPackedIr R sys s) (stepPackedIr B sys s) := by
    intro hin hfr
    have htest := inS_test hin hlt
    have hsame := hc.same s.vm.pc hlt htest
    have hclosed := hc.closed s.vm.pc hlt htest
    have hcalls := hc.calls s.vm.pc hlt htest
    obtain ⟨n0, hstand⟩ := hinv.stands
    have hlands := hland n0 s.vm hstand hlt htest
    rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
    · rw [hR, hB, hsame, he]
      simp only [stepOpView]
      exact ⟨rfl, rfl⟩
    · have hcong : stepOpView R sys (.ofInsn i) { s with coldMidBlock := false } false =
          stepOpView B sys (.ofInsn i) { s with coldMidBlock := false } false :=
        stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp
          (fun hm => absurd hm (ofInsn_not_macro i))
      rw [hi] at hB hclosed hcalls hlands
      rw [hR, hsame, hi, hcong, ← hB]
      cases ho : stepPackedIr B sys s with
      | halt c vm => exact ⟨rfl, rfl⟩
      | cont s' =>
        have hwf' : RegsWf s'.vm :=
          (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
            false hinv.wf).1 (hB ▸ ho)
        have htr := hinv.trace_next s' ho
        refine ⟨rfl, ?_⟩
        rcases stepOpView_ofInsn_kept M.stops B sys hsys hM.halt S i { s with coldMidBlock := false } s'
            hinv.wf hclosed hfr (hB ▸ ho) with ⟨r, hr, hflag, hpc', hlo, hhi, hfr'⟩ | ⟨hw, hin', hfr'⟩
        · subst hr
          obtain ⟨hlead, hne⟩ : B.isLeader s'.vm.pc = true ∧ s'.vm.pc ≠ B.entryPc := by
            rw [hpc']; exact hlands r rfl hlo (by rw [hpc'] at hhi; exact hhi)
          have hS := hcalls r rfl s'.vm.pc hhi hlead hne
          exact { wf := hwf', warm := by rw [hflag, hlead]; rfl, trace := htr,
                  phase := Or.inr (Or.inl ⟨by simp only [inS, hS, Bool.or_true], hfr'⟩) }
        · exact { wf := hwf', warm := hw, trace := htr, phase := Or.inr (Or.inl ⟨hin', hfr'⟩) }
      | contSpan ex s' sv =>
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
      | haltSpan ex c vm sv =>
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)
  -- a slot whose step cannot end in a span
  have hview : ∀ s', stepPackedIr B sys s = .cont s' → stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false = .cont s' := fun s' h => hB ▸ h
  -- inside a call that is taken in one step
  have hthrough : ∀ t1 T1, Pre M obs B R C S V t1 T1 → S.test s.vm.pc = true → (∀ s', stepPackedIr B sys s = .cont s' → Through B sys S (Tracks t1 T1) s') →
      StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys init s1) (stepPackedIr R sys s) (stepPackedIr B sys s) := by
    intro t1 T1 hpre1 htest hnext
    have hsame := hc.same s.vm.pc hlt htest
    rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
    · rw [hR, hB, hsame, he]
      simp only [stepOpView]
      exact ⟨rfl, rfl⟩
    · have hcong : stepOpView R sys (.ofInsn i) { s with coldMidBlock := false } false = stepOpView B sys (.ofInsn i) { s with coldMidBlock := false } false :=
        stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp (fun hm => absurd hm (ofInsn_not_macro i))
      rw [hi] at hB
      rw [hR, hsame, hi, hcong, ← hB]
      cases ho : stepPackedIr B sys s with
      | halt c vm => exact ⟨rfl, rfl⟩
      | cont s' =>
        have hth := hnext s' ho
        have hw : s'.coldMidBlock = false := by cases hth with | here _ h => exact h.2 | step _ h _ _ => exact h
        exact ⟨rfl, { wf := (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false }) false hinv.wf).1 (hB ▸ ho), warm := hw,
                      trace := hinv.trace_next s' ho, phase := Or.inr (Or.inr ⟨t1, T1, hpre1, hth⟩) }⟩
      | contSpan ex s' sv => exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
      | haltSpan ex c vm sv => exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)
  have hphase : (∃ t T, Pre M obs B R C S V t T ∧ PrefixRel T s.vm t) ∨ StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys init s1) (stepPackedIr R sys s) (stepPackedIr B sys s) := by
    rcases hinv.phase with h | ⟨hin, hfr⟩ | ⟨t1, T1, hpre1, hth⟩
    · exact .inl h
    · exact .inr (hkept hin hfr)
    · cases hth with
      | here _ h => exact .inl ⟨t1, T1, hpre1, h.1⟩
      | step _ _ h2 h3 => exact .inr (hthrough t1 T1 hpre1 h2 h3)
  rcases hphase with ⟨t0, T0, hpre0, hrel0⟩ | hdone
  rotate_left
  · exact hdone
  obtain ⟨t, T, hpre, hrel⟩ := hpre0.head hV hrel0
  cases hpre with
  | leaf hin hall =>
    exact hkept (by rw [hrel.pc]; exact hin) (framesIn_of_rel hrel.frames hall)
  | fork off hlt' hsame hoff hpa hpb =>
    have hsl : R.getSlot s.vm.pc = B.getSlot s.vm.pc := by rw [hrel.pc]; exact hsame
    have hoff' : condOff (B.getSlot s.vm.pc) = some off := by rw [hrel.pc]; exact hoff
    have hcong : stepOpView R sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false =
        stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false :=
      stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp
        (fun hm => absurd hm (condOff_not_macro _ off hoff'))
    obtain ⟨b, hb⟩ := fork_step B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } off hoff'
    have hBs := hB.trans hb
    rw [hR, hsl, hcong, ← hB, hBs]
    refine ⟨rfl, ?_⟩
    exact
      { wf := hinv.wf
        warm := rfl
        trace := hinv.trace_next _ hBs
        phase := Or.inl (by
          cases b with
          | true =>
            exact ⟨_, T, hpa, hrel.jump (s.vm.cu - 1) _ _
              (by simp only [↓reduceIte]; rw [hrel.pc])⟩
          | false =>
            exact ⟨_, T, hpb, hrel.jump (s.vm.cu - 1) _ _
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrel.pc])⟩) }
  | stop hlt' hst hsame _ =>
    have hsl : R.getSlot s.vm.pc = B.getSlot s.vm.pc := by rw [hrel.pc]; exact hsame
    rw [← hrel.pc] at hst
    cases hop : B.getSlot s.vm.pc with
    | callSyscall h =>
      rw [hop] at hst
      rw [hop] at hsl hB
      rw [hsl] at hR
      rw [hR, hB]
      simp only [stepOpView]
      cases hcall : sys h { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + IrOpView.slotSpan (.callSyscall h) } with
      | cont s' => exact absurd hcall (hM.halt h _ s' hst)
      | halt c vm' => exact ⟨rfl, rfl⟩
    | _ => rw [hop] at hst; cases hst
  | trap hlt' hsame htr =>
    have hsl : R.getSlot s.vm.pc = B.getSlot s.vm.pc := by rw [hrel.pc]; exact hsame
    have hcong : stepOpView R sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false = stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false :=
      stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp (fun hm => by obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ := hm; rw [← hrel.pc] at htr; rw [hm] at htr; cases htr)
    rw [← hrel.pc] at htr
    obtain ⟨c, vm, hh⟩ := trapsAt_halts (B := B) (sys := sys) (s := { s with coldMidBlock := false }) htr hrel
    rw [hR, hsl, hcong, hh, hB, hh]; exact ⟨rfl, rfl⟩
  | call f y z hlt' hsame hcall hf hcert hcert2 =>
    have hsl : R.getSlot s.vm.pc = B.getSlot s.vm.pc := by rw [hrel.pc]; exact hsame
    obtain ⟨g, hg⟩ := C.call hcall
    rw [← hrel.pc] at hg
    have hcong : stepOpView R sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false = stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false :=
      stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp (fun hm => by rw [hg] at hm; obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ := hm; cases hm)
    rw [hR, hsl, hcong, ← hB]
    cases ho : stepPackedIr B sys s with
    | halt c vm => exact ⟨rfl, rfl⟩
    | cont s' =>
      have hv := hview s' ho
      have hth := C.sound hc.closed hcall hf sys { s with coldMidBlock := false } ⟨hrel, rfl⟩ s' (by rw [← hrel.pc]; exact hv)
      have hwf := (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false }) false hinv.wf).1 hv
      rcases hth with hth | ⟨x, hx, hth⟩
      · have hw : s'.coldMidBlock = false := by cases hth with | here _ h => exact h.2 | step _ h _ _ => exact h
        exact ⟨rfl, { wf := hwf, warm := hw, trace := hinv.trace_next s' ho, phase := Or.inr (Or.inr ⟨y.t, y.T, hcert, hth⟩) }⟩
      · exact ⟨rfl, { wf := hwf, warm := hth.2, trace := hinv.trace_next s' ho, phase := Or.inl ⟨x.t, x.T, hcert2 x hx, hth.1⟩ }⟩
    | contSpan ex s' sv =>
      rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
      · rw [he] at hg; cases hg
      · rw [hi] at hB; exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
    | haltSpan ex c vm sv =>
      rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
      · rw [he] at hg; cases hg
      · rw [hi] at hB; exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)
  | step t' T' hlt' hag _ hstep hcert =>
    have hrel0 : PrefixRel T ({ s with coldMidBlock := false } : PackedIrState).vm t := hrel
    have hsound := cstepOp_sound M B sys hM (B.getSlot t.pc) { s with coldMidBlock := false }
      t T t' T' hrel0 hstep
    have hagree := opAgrees_step M.stops B R S hc sys { s with coldMidBlock := false } t T hrel0 hlt' hag
    have hpcs : ({ s with coldMidBlock := false } : PackedIrState).vm.pc = s.vm.pc := rfl
    rw [hpcs] at hagree
    rw [← hrel.pc] at hsound hstep
    rw [hR, hagree, ← hB]
    cases ho : stepPackedIr B sys s with
    | halt c vm => exact ⟨rfl, rfl⟩
    | cont s' =>
      obtain ⟨hrel', hw'⟩ := hsound s' (hB ▸ ho)
      refine ⟨rfl, ?_⟩
      exact
        { wf := (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
            false hinv.wf).1 (hB ▸ ho)
          warm := hw'
          trace := hinv.trace_next s' ho
          phase := Or.inl ⟨t', T', hcert, hrel'⟩ }
    | contSpan ex s' sv =>
      rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
      · rw [he] at hstep; simp only [cstepOp] at hstep; cases hstep
      · rw [hi] at hB
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
    | haltSpan ex c vm sv =>
      rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
      · rw [he] at hstep; simp only [cstepOp] at hstep; cases hstep
      · rw [hi] at hB
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)

theorem Inv.init {M : SysModel} {obs : SysObs} {B R : PackedIrProg} {C : CallTable M.stops B} {S : BitSet}
    {V : PrefixState → Prop} {sys : SyscallHandler} {t : VmState} {T : Marks} (hcert : Pre M obs B R C S V t T) {st : VmState}
    (hrel : PrefixRel T st t) : Inv M obs B R C S V sys { vm := st } { vm := st } where
  wf := by
    show 11 ≤ st.regs.size
    rw [hrel.regs.size]; exact hrel.regs.wf
  warm := rfl
  trace := ⟨0, fun m => by rw [Nat.zero_add]⟩
  phase := Or.inl ⟨t, T, hcert, hrel⟩

/-- **Certified residuals are exchangeable.** For every state related to the template, the
    residual and the base agree at every fuel, provided indirect calls made in the kept set enter
    landing points. -/
theorem certified_sim (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet)
    (V : PrefixState → Prop) (hV : ∀ v, V v → PreHead M obs B R C S V v.t v.T)
    (hc : Certified M.stops B R S) (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys)
    (t : VmState) (T : Marks) (hcert : Pre M obs B R C S V t T) (st : VmState) (hrel : PrefixRel T st t)
    (hland : KeptCallsLand B S sys { vm := st }) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel R sys fuel st) (packedSemantics.runFuel B sys fuel st) := by
  refine runFuel_obsEq_of_stepRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys { vm := st } s1)
    (fun _ _ h => by rw [h.1]) ?_ fuel st ⟨rfl, Inv.init hcert hrel⟩
  intro s2 s1 ⟨heq, hinv⟩
  subst heq
  exact certified_step M obs B R C S V hV hc sys hM hsys _ hland s2 hinv

/-- Without a kept indirect call there is nothing to assume. -/
theorem keptCallsLand_of_none {B : PackedIrProg} {S : BitSet}
    (hfree : ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc ≠ .callReg r)
    (sys : SyscallHandler) (init : PackedIrState) : KeptCallsLand B S sys init :=
  fun _ vm _ hlt hS r hr => absurd hr (hfree vm.pc hlt hS r)

/-! ## 5. The system calls of a run -/

/-- Lockstep lifter for one program under two handlers. -/
theorem runState_obsEq_of_stepRel2 {p : PackedIrProg} {sys' sys : SyscallHandler}
    (Rel : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, Rel st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, Rel st1 st2 →
      StepOutcomeRel Rel (stepPackedIr p sys' st1) (stepPackedIr p sys st2)) :
    ∀ (fuel : Nat) (st1 st2 : PackedIrState), Rel st1 st2 →
      OutcomeObsEq (packedSemantics.runState p sys' fuel st1)
                   (packedSemantics.runState p sys fuel st2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st1 st2 hR
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState]
      rw [hvm st1 st2 hR]; exact OutcomeObsEq.refl _
    | succ f =>
      simp only [PackedSemantics.runState, packedSemantics]
      have hs := hstep st1 st2 hR
      cases h1 : stepPackedIr p sys' st1 <;> cases h2 : stepPackedIr p sys st2 <;>
        rw [h1, h2] at hs
      case cont.cont =>
        exact ih f (Nat.lt_succ_self f) _ _ hs
      case contSpan.contSpan =>
        obtain ⟨rfl, hR', hsv⟩ := hs
        dsimp only
        split
        · exact ih (f - _) (by omega) _ _ hR'
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      case halt.halt =>
        obtain ⟨rfl, rfl⟩ := hs
        exact OutcomeObsEq.refl _
      case haltSpan.haltSpan =>
        obtain ⟨rfl, rfl, rfl, hsv⟩ := hs
        dsimp only
        split
        · exact OutcomeObsEq.refl _
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      all_goals exact False.elim hs

/-- A step consults the handler at a syscall slot only, with the state after the debit. -/
theorem stepOpView_handler (B : PackedIrProg) (sys sys' : SyscallHandler) (op : IrOpView)
    (s : PackedIrState)
    (h : ∀ hash, op = .callSyscall hash →
      sys' hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } =
        sys hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 }) :
    stepOpView B sys' op s false = stepOpView B sys op s false := by
  cases op with
  | callSyscall hash =>
    have := h hash rfl
    simp only [stepOpView, IrOpView.slotSpan]
    rw [this]
  | _ => rfl

/-- **The run is confined to the allowed system calls.** Let `A` say which calls (hash and the
    state the handler receives) are allowed, such that `obs` implies it on every state the template
    covers and every kept syscall slot satisfies it. Then replacing the handler by any handler that
    agrees on allowed calls leaves the outcome of every matching run of the base unchanged.
    Nothing else is assumed about the replacement. -/
theorem certified_confined (M : SysModel) (obs : SysObs) (B R : PackedIrProg) (C : CallTable M.stops B) (S : BitSet)
    (V : PrefixState → Prop) (hV : ∀ v, V v → PreHead M obs B R C S V v.t v.T)
    (hc : Certified M.stops B R S) (sys sys' : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys)
    (A : UInt32 → VmState → Prop)
    (hobs : ∀ h s t T, PrefixRel T s t → obs h t T = true → A h s)
    (hkeptA : ∀ pc, pc < B.numSlots → S.test pc = true → ∀ h, B.getSlot pc = .callSyscall h →
      ∀ s, A h s)
    (hsame : ∀ h s, A h s → sys' h s = sys h s)
    (t : VmState) (T : Marks) (hcert : Pre M obs B R C S V t T) (st : VmState) (hrel : PrefixRel T st t)
    (hland : KeptCallsLand B S sys { vm := st }) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel B sys' fuel st) (packedSemantics.runFuel B sys fuel st) := by
  refine runState_obsEq_of_stepRel2 (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys { vm := st } s1)
    (fun _ _ h => by rw [h.1]) ?_ fuel { vm := st } { vm := st } ⟨rfl, Inv.init hcert hrel⟩
  intro s2 s ⟨heq, hinv⟩
  subst heq
  have hself : StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv M obs B R C S V sys { vm := st } s1)
      (stepPackedIr B sys s2) (stepPackedIr B sys s2) := by
    have h1 := certified_step M obs B R C S V hV hc sys hM hsys _ hland s2 hinv
    cases hr : stepPackedIr R sys s2 <;> cases hb : stepPackedIr B sys s2 <;> rw [hr, hb] at h1
    case cont.cont => exact ⟨rfl, h1.2⟩
    case halt.halt => exact ⟨rfl, rfl⟩
    case contSpan.contSpan => exact ⟨rfl, ⟨rfl, h1.2.1.2⟩, fun _ => rfl⟩
    case haltSpan.haltSpan => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    all_goals exact False.elim h1
  by_cases hcu : s2.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s2.vm.pc < B.numSlots
  rotate_left
  · simp only [stepPackedIr, hcu, Nat.le_of_not_gt hlt, ↓reduceIte]; exact ⟨rfl, rfl⟩
  have heq : stepPackedIr B sys' s2 = stepPackedIr B sys s2 := by
    rw [step_warm B sys' s2 hcu hlt hinv.warm, step_warm B sys s2 hcu hlt hinv.warm]
    refine stepOpView_handler B sys sys' _ _ (fun hash hop => hsame _ _ ?_)
    have hphase : (∃ t T, Pre M obs B R C S V t T ∧ PrefixRel T s2.vm t) ∨ inS S B.numSlots s2.vm.pc = true := by
      rcases hinv.phase with h | ⟨hin, _⟩ | ⟨t1, T1, hpre1, hth⟩
      · exact .inl h
      · exact .inr hin
      · cases hth with
        | here _ h => exact .inl ⟨t1, T1, hpre1, h.1⟩
        | step _ _ h2 _ => exact .inr (by simp only [inS, h2, Bool.or_true])
    rcases hphase with ⟨t0, T0, hpre0, hrel0⟩ | hin
    · obtain ⟨t, T, hpre, hrel⟩ := hpre0.head hV hrel0
      cases hpre with
      | leaf hin _ =>
        rw [← hrel.pc] at hin
        exact hkeptA _ hlt (inS_test hin hlt) hash hop _
      | fork off _ _ hoff _ _ =>
        rw [← hrel.pc, hop] at hoff; cases hoff
      | stop _ _ _ hob =>
        rw [← hrel.pc, hop] at hob
        simp only [obsOk] at hob
        exact hobs hash _ _ T (hrel.jump (s2.vm.cu - 1) _ _ (congrArg (· + 1) hrel.pc)) hob
      | trap _ _ htr =>
        rw [← hrel.pc, hop] at htr; cases htr
      | call f y z _ _ hcall _ _ _ =>
        obtain ⟨g, hg⟩ := C.call hcall
        rw [← hrel.pc, hop] at hg; cases hg
      | step t' T' _ _ hob _ _ =>
        rw [← hrel.pc, hop] at hob
        simp only [obsOk] at hob
        exact hobs hash _ _ T (hrel.jump (s2.vm.cu - 1) _ _ (congrArg (· + 1) hrel.pc)) hob
    · exact hkeptA _ hlt (inS_test hin hlt) hash hop _
  rw [heq]
  exact hself

#trjitt_verify_axioms certified_step
#trjitt_verify_axioms certified_sim
#trjitt_verify_axioms certified_confined

end Trjitt.Ir.SlotSpec
