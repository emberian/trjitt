-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecReentry
import Trjitt.Ir.SlotSpecialize

/-!
# Phases and bail-outs (`Trjitt.Ir.SlotSpec`)

After its first branch on a per-call value a program goes on to do long stretches of work that is the same for every call of an envelope. A *phase* is such a
stretch: at its first pc the residual jumps to a stub that writes what the stretch leaves behind and charges what it costs. The check runs the original and the
residual from one and the same abstract state (`phaseRun`) and compares where they get (`agreeBy`), so nothing is assumed of the stub.

The same function is called from many places, and what is known differs from one to the next. So the residual has the slots of the original, unchanged, and behind them
copies of functions, one for each place a copy is called from. A map `φ` takes every slot of a copy to the slot it was copied from. The states of the two programs are
then equal up to `φ` on the pc and the return addresses.

A path need not be followed to its end either. Before the program has invoked another one, the residual may *bail out*: it makes the system call `SYS_BAIL`, and
the host undoes the writes of the call and runs the original program.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Decompile.FissionCert (byteOf)

/-- The system call of a residual that gives up: the host runs the original program instead. -/
def SYS_BAIL : UInt32 := 0x7472_4a42

/-! ## 1. Running a phase -/

/-- `skipStep`, and the no-ops a stub pays the units of its phase with. -/
def phaseStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) (a : Trail) : Option Trail :=
  match P.getSlot a.t.pc with
  | .nop n => if a.t.pc < P.numSlots then some { a with t := { a.t with pc := a.t.pc + 1 }, k := a.k + Nat.max 1 n.toNat } else none
  | _ => skipStep c allow M P a

def phaseRun (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) : Nat → Trail → Option Trail
  | 0, a => some a
  | n + 1, a => (phaseStep c allow M P a).bind (phaseRun c allow M P n)

/-- Where the bytes of the state a phase begins in are found: the stack, the heap, the input, eleven registers, and four saved registers a frame. -/
structure Layout where
  heap  : Nat
  input : Nat
  regs  : Nat
  fr    : Nat

def layoutOf (t : VmState) : Layout :=
  let h := t.mem.stack.data.size
  let i := h + t.mem.heap.data.size
  let r := i + t.mem.input.data.size
  ⟨h, i, r, r + 88⟩

/-- Every marked byte of the state has itself as its source. -/
def Prov.here (t : VmState) (T : Marks) : Prov :=
  let l := layoutOf t
  let own (o n : Nat) (mk : ByteArray) : Array Nat := (Array.range n).map fun i => if mk.get! i = 0 then 0 else 257 + o + i
  let word (o : Nat) (m : Bool) : Srcs := if m then (Array.range 8).map fun i => 257 + o + i else #[]
  { regs := (Array.range 11).map fun r => word (l.regs + 8 * r) (T.regs.get! r != 0)
    stack := own 0 t.mem.stack.data.size T.stack
    heap := own l.heap t.mem.heap.data.size T.heap
    input := own l.input t.mem.input.data.size T.input
    fr := (Array.range t.frames.size).map fun k =>
      let m := T.fm[k]!
      let o := l.fr + 32 * k
      (word o m.m6, word (o + 8) m.m7, word (o + 16) m.m8, word (o + 24) m.m9) }

/-- `Prov.here`, with one pass over the marks of a region. -/
def Prov.hereFast (t : VmState) (T : Marks) : Prov :=
  let l := layoutOf t
  let word (o : Nat) (m : Bool) : Srcs := if m then (Array.range 8).map fun i => 257 + o + i else #[]
  { regs := (Array.range 11).map fun r => word (l.regs + 8 * r) (T.regs.get! r != 0)
    stack := initMarkedSrcFast T.stack 257 t.mem.stack.data.size
    heap := initMarkedSrcFast T.heap (257 + l.heap) t.mem.heap.data.size
    input := initMarkedSrcFast T.input (257 + l.input) t.mem.input.data.size
    fr := (Array.range t.frames.size).map fun k =>
      let m := T.fm[k]!
      let o := l.fr + 32 * k
      (word o m.m6, word (o + 8) m.m7, word (o + 16) m.m8, word (o + 24) m.m9) }

@[csimp] theorem provHere_eq_fast : @Prov.here = @Prov.hereFast := by
  funext t T
  unfold Prov.here Prov.hereFast
  simp only [initMarkedSrcFast_eq, Nat.add_zero]

/-- Where the slots of the residual come from: the first `n` from themselves, the others from `tab`. -/
structure Origin where
  n   : Nat
  tab : Array Nat
  deriving Inhabited

def Origin.at (φ : Origin) (p : Nat) : Nat := if p < φ.n then p else φ.tab.getD (p - φ.n) p

/-- The state of the original that a state of the residual stands for. -/
def Origin.map (φ : Origin) (t : VmState) : VmState :=
  { t with pc := φ.at t.pc, frames := t.frames.map fun f => { f with returnPc := φ.at f.returnPc } }

/-- `agree`, where `b` is a state of the residual. -/
def agreeBy (φ : Origin) (a b : Trail) : Bool :=
  decide (a.t.pc = φ.at b.t.pc) && decide (a.t.regs.size = 11) && decide (b.t.regs.size = 11) &&
  allBelow (fun r => sameWord (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) a.t.regs[r]! (b.T.regs.get! r != 0) (b.S.regs.getD r #[]) b.t.regs[r]!) 11 &&
  decide (a.t.frames.size = b.t.frames.size) &&
  (let mapped := { b with t := φ.map b.t }; allBelow (sameFrame a mapped) a.t.frames.size) &&
  sameBytes a.T.stack a.S.stack a.t.mem.stack b.T.stack b.S.stack b.t.mem.stack &&
  sameBytes a.T.heap a.S.heap a.t.mem.heap b.T.heap b.S.heap b.t.mem.heap &&
  sameBytes a.T.input a.S.input a.t.mem.input b.T.input b.S.input b.t.mem.input &&
  decide (a.t.mem.extRegions.size = 0) && decide (b.t.mem.extRegions.size = 0)

/-- From the state `x` of the residual, `m` of its steps lead where `n` steps of the original lead, in the same units. -/
def glue (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (φ : Origin) (B R : PackedIrProg) (n m : Nat) (x : PrefixState) : Option PrefixState :=
  let S := Prov.here x.t x.T
  match phaseRun c allow M B n ⟨φ.map x.t, x.T, S, 0⟩, phaseRun c allow M R m ⟨x.t, x.T, S, 0⟩ with
  | some a, some b => if agreeBy φ a b && decide (a.k = b.k) then some ⟨b.t, b.T⟩ else none
  | _, _ => none

/-! ## 2. The certificate -/

/-- Phases of a residual: by first pc the steps of the original and of the residual. -/
abbrev Phases := Std.HashMap Nat (Nat × Nat)

/-- An abstract state of the residual, and whether the program may have invoked another one on the way. -/
structure PhState where
  x   : PrefixState
  inv : Bool
  /-- For the planner: where the paths merged here last left the way of the template's own run. -/
  last : List Nat := []
  deriving Inhabited

/-- The operation faults in every call: it accesses memory at a known address outside of every region. -/
def faults (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  match op with
  | .ldx w _ r o => !T.reg r && (locateAll P.cfg t.mem w.bytes (t.getReg r + sextInt64 o.toInt)).isNone
  | .stx w r _ o | .stImm w r o _ =>
    !T.reg r && (match locateAll P.cfg t.mem w.bytes (t.getReg r + sextInt64 o.toInt) with
      | none => true
      | some (loc, _) => !(getLoc t.mem loc).writable || (match loc with | .flat .rodata => true | _ => false))
  | _ => false

/-- The program ends here in every call. -/
def ends (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  faults P op t T || (match op with | .exit => t.frames.size == 0 | _ => false)

def invokes : IrOpView → Bool
  | .callSyscall h => isCpiHash h
  | _ => false

/-- The slot `o` of the residual at `p` does what the slot `op` of the original at `φ p` does, and every way on from there leads to the same place. For an indirect call this says
nothing of its target. -/
def slotFollows (φ : Origin) (B R : PackedIrProg) (p : Nat) (op o : IrOpView) : Bool :=
  let next := decide (φ.at (p + 1) = φ.at p + 1)
  match op, o with
  | .jcc64Imm c d f i, .jcc64Imm c' d' f' i' => decide (c = c') && decide (d = d') && decide (i = i') && next && decide (φ.at (jumpTargetPc p f') = jumpTargetPc (φ.at p) f)
  | .jcc64Reg c d r f, .jcc64Reg c' d' r' f' => decide (c = c') && decide (d = d') && decide (r = r') && next && decide (φ.at (jumpTargetPc p f') = jumpTargetPc (φ.at p) f)
  | .jcc32Imm c d f i, .jcc32Imm c' d' f' i' => decide (c = c') && decide (d = d') && decide (i = i') && next && decide (φ.at (jumpTargetPc p f') = jumpTargetPc (φ.at p) f)
  | .jcc32Reg c d r f, .jcc32Reg c' d' r' f' => decide (c = c') && decide (d = d') && decide (r = r') && next && decide (φ.at (jumpTargetPc p f') = jumpTargetPc (φ.at p) f)
  | .ja f, .ja f' => decide (φ.at (jumpTargetPc p f') = jumpTargetPc (φ.at p) f)
  | .callImm g, .callImm g' => next && decide (φ.at g'.toNat = g.toNat) && decide (g.toNat < B.numSlots) && decide (g'.toNat < R.numSlots) &&
    !(B.getSlot g.toNat == .empty) && !(R.getSlot g'.toNat == .empty)
  | .lddw d v, .lddw d' v' => decide (d = d') && decide (v = v') && decide (φ.at (p + 2) = φ.at p + 2)
  | .exit, .exit | .empty, .empty => true
  | op, o => decide (op = o) && next && (match op with
    | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .ldx .. | .stx .. | .stImm .. | .callSyscall _ | .callReg _ => true
    | _ => false)

/-- `slotFollows`, or a direct call in place of an indirect one with a known target. -/
def followsAt (φ : Origin) (B R : PackedIrProg) (op o : IrOpView) (t : VmState) (T : Marks) : Bool :=
  match op, o with
  | .callReg r, .callImm g => !T.reg r && !(t.getReg r < B.cfg.textVaddr) && decide (φ.at g.toNat = callxTarget B (t.getReg r)) && decide (φ.at g.toNat < B.numSlots) && decide (φ.at (t.pc + 1) = φ.at t.pc + 1)
  | .callReg r, .callReg q => decide (r = q) && !T.reg r && decide (callxTarget B (t.getReg r) < φ.n) && decide (φ.at (t.pc + 1) = φ.at t.pc + 1)
  | op, o => slotFollows φ B R t.pc op o

/-- The slots `K` of the residual follow the original from any state at all: with `L` for the targets of indirect calls. -/
def keptOk (φ : Origin) (stops : UInt32 → Bool) (L : BitSet) (B R : PackedIrProg) (K : BitSet) : Bool :=
  allBelow (fun p => !K.test p || (decide (φ.at p < B.numSlots) && !(R.getSlot p == .callSyscall SYS_BAIL) && slotFollows φ B R p (B.getSlot (φ.at p)) (R.getSlot p) && succsOk stops K R.numSlots p (R.getSlot p) &&
    (match R.getSlot p with | .callReg _ => allBelow (fun x => !L.test x || K.test x) φ.n | _ => true))) R.numSlots

/-- What is left of the limits, and the recorded loop heads: those of states before any invocation, from where the residual may still give up, and those of the others. -/
structure PhBudget where
  steps  : Nat
  forks  : Nat
  heads  : Heads
  headsI : Heads
  deriving Inhabited

/-- Arrive among the heads that belong to the state. -/
def arriveAt (h hI : Heads) (inv : Bool) (x : PrefixState) : Option (PrefixState × Heads × Heads) :=
  if inv then (hI.arrive x).map fun (y, k) => (y, h, k) else (h.arrive x).map fun (y, k) => (y, k, hI)

def isKept (R : PackedIrProg) (K : BitSet) (t : VmState) : Bool := inS K R.numSlots t.pc && t.frames.all fun f => inS K R.numSlots f.returnPc

/-- What the certificate consists of. `G` is the program whose control flow orders the paths. -/
structure PhCert where
  G : PackedIrProg
  φ : Origin
  K : BitSet
  H : Phases

/-- One checked step of the residual `R` against the original program `B`. -/
def phStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert) (y : PhState) (b : PhBudget) :
    Except Nat (JoinExplore.Out PhState × PhBudget) :=
  match b with
  | ⟨steps, forks, h, hI⟩ =>
  match arriveAt h hI y.inv y.x with
  | none => .ok (.done, ⟨steps, forks, h, hI⟩)
  | some (⟨t, T⟩, h, hI) =>
    let pc := t.pc
    let inv := y.inv
    if isKept R C.K t then .ok (.done, ⟨steps, forks, h, hI⟩)
    else if ¬ pc < R.numSlots ∨ ¬ C.φ.at pc < B.numSlots ∨ steps = 0 then .error pc
    else if R.getSlot pc = .callSyscall SYS_BAIL then if inv then .error pc else .ok (.done, ⟨steps, forks, h, hI⟩)
    else
      match C.H[pc]? with
      | some (n, m) =>
        if n = 0 ∨ m = 0 then .error pc else
        match glue c allow M C.φ B R n m ⟨t, T⟩ with
        | some z => .ok (.one ⟨z, inv, []⟩, ⟨steps - 1, forks, h, hI⟩)
        | none => .error pc
      | none =>
        let op := R.getSlot pc
        if followsAt C.φ B R (B.getSlot (C.φ.at pc)) op t T then
          match forkOff T op with
          | some off =>
            if forks = 0 then .error pc
            else .ok (.two ⟨⟨{ t with pc := jumpTargetPc pc off }, T⟩, inv, []⟩ ⟨⟨{ t with pc := pc + 1 }, T⟩, inv, []⟩,
              ⟨steps - 1, forks - 1, h.note C.G op t false, hI.note C.G op t false⟩)
          | none =>
            if stopsAt M op || ends R op t T then .ok (.done, ⟨steps, forks, h, hI⟩)
            else
              match cstepOp M R op t T with
              | none => .error pc
              | some (t', T') => .ok (.one ⟨⟨t', T'⟩, inv || invokes op, []⟩, ⟨steps - 1, forks, h.note C.G op t true, hI.note C.G op t true⟩)
        else .error pc

def phMachine {α ε : Type} (G : PackedIrProg) (step : PhState → α → Except ε (JoinExplore.Out PhState × α)) (outOfFuel : PhState → ε) : JoinExplore.Machine PhState α ε :=
  { graph := flowGraph G
    pc := fun y => y.x.t.pc
    depth := fun y => y.x.t.frames.size
    sites := fun y => y.x.t.frames.toList.map (·.returnPc - 1)
    step
    join := fun x y => (joinState x.x.t x.x.T y.x.t y.x.T).map fun p => ⟨⟨p.1, p.2⟩, x.inv || y.inv, y.last.foldl (fun l e => if l.contains e || l.length > 60 then l else l ++ [e]) x.last⟩
    score := fun live x y lim => joinCost live x.x.t x.x.T y.x.t y.x.T lim
    joined := id
    outOfFuel }

/-- **The certificate of a residual with phases.** `none`: it is right; otherwise the pc where it fails. -/
def certPhases (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert) (L : BitSet) (lim : PrefixLimits) (t : VmState) (T : Marks) : Option Nat :=
  if !(decide (R.version = B.version) && decide (R.cfg = B.cfg) && decide (C.φ.n = B.numSlots) && decide (B.numSlots ≤ R.numSlots) && decide (C.φ.n + C.φ.tab.size ≤ R.numSlots) &&
      allBelow B.isLeader B.numSlots && keptOk C.φ M.stops L B R C.K) then some 0
  else
    match JoinExplore.explore (phMachine C.G (phStep c allow M B R C) (fun y => y.x.t.pc)) prefixPolicy (prefixFuel lim.steps) ⟨⟨t, T⟩, false, []⟩ ⟨lim.steps, lim.forks, Heads.start C.G, Heads.start C.G⟩ with
    | .ok _ => none
    | .error e => some e

end Trjitt.Ir.SlotSpec

#trjitt_verify_axioms Trjitt.Ir.SlotSpec.provHere_eq_fast
