-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindLoopExit

/-!
# Re-enter compiled settlement after a loop

The prefix has an ordinary handover spill. The second artifact is learned
from the state at the normal exit, with the remaining CPI transcript.
Equal training values need not be invariants. Discard loop destinations
and touched memory even when every training run wrote the same value.
Check the surviving words again on entry. No initial fact is assumed there.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

namespace LoopExit

/-- Effective byte ranges written during training, including nested calls.
    A syscall whose footprint is unavailable disqualifies every memory pin. -/
structure Stores where
  ranges : List (Nat × Nat) := []
  opaqueCall : Bool := false

def Stores.note (s : Stores) (q : VmState) : Option Insn → Stores
  | some (.stx w r _ off) | some (.stImm w r off _) =>
    let a := (q.getReg r + offV off).toNat
    { s with ranges := (a, a + w.bytes.toNat) :: s.ranges }
  | some (.callSyscall _) => { s with opaqueCall := true }
  | _ => s

def Stores.clean (s : Stores) (a : UInt64) (w : MemWidth) : Bool :=
  !s.opaqueCall && s.ranges.all fun r => decide (a.toNat + w.bytes.toNat ≤ r.1 ∨ r.2 ≤ a.toNat)

/-- Follow the middle piece only after seeing the head, including when
    another route can reach the same settlement without entering the loop. -/
def through (P : VerifiedProgram) (sys : SyscallHandler) (c : LoopExit) :
    Nat → Come → Stores → Option (Come × Stores)
  | 0, _, _ => none
  | n+1, x, s =>
    let q := x.st
    let deep := max x.deep (q.getReg 10)
    if q.pc == c.after && q.frames.isEmpty then some ({ x with deep }, s)
    else match stepWith P sys q x.calls with
    | (.cont t, calls) => through P sys c n ⟨t, calls, x.steps+1, deep⟩ (s.note q (P.insns.getD q.pc none))
    | _ => none

/-- Header hints are address/width pairs. Their values come from the
    checkpoints and are checked by Midway.holds like the other pins. -/
def widen (regs : List Nat) (s : Stores) (e : Midway)
    (headers : List (UInt64 × MemWidth × UInt64)) : Midway :=
  { e with
    pins := e.pins.mapIdx fun i pin => if regs.contains i then none else pin
    dead := e.dead.filter fun i => !regs.contains i
    words := ((e.words ++ headers).filter fun w => s.clean w.1 w.2.1).take wordsMost }

theorem widened {regs : List Nat} {s : Stores} {e : Midway} {headers} :
    let E := widen regs s e headers
    (∀ i ∈ regs, E.reg i = some (.v i 0)) ∧ (∀ w ∈ E.words, s.clean w.1 w.2.1 = true) := by
  intro E
  constructor
  · intro i hi
    have hn : i ∉ E.dead := by simp [E, widen, hi]
    have hp : E.pins.getD i none = none := by
      by_cases h : i < e.pins.size <;>
        simp [E, widen, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, h, hi]
    simp [Midway.reg, hn, hp]
  · intro w hw
    exact (List.mem_filter.mp (List.mem_of_mem_take hw)).2

/-- The active bin can coincide on every training run. A one-byte
    overlapping store still invalidates it. The next word survives. -/
theorem bin_widening :
    let e : Midway := {
      pc := 52, pins := Array.replicate 11 (some 9), dead := [7],
      words := [(0x400000020,.b8,9), (0x400000028,.b8,20)] }
    let E := widen [5,7,9] ⟨[(0x400000027,0x400000028)], false⟩ e []
    E.reg 7 = some (.v 7 0) ∧ E.reg 9 = some (.v 9 0) ∧ E.reg 6 = some (.k 9) ∧
    E.words = [(0x400000028,.b8,20)] ∧ e.reg 9 ≠ E.reg 9 := by decide +kernel

end LoopExit

/-- The selected region and the two lowered programs refer to the same
    entry and exit. The prefix handover has no suspended callers. -/
structure Reentry (P : Loaded) (W : Changes) where
  region : LoopExit
  code : KeptSandwich P W
  checked : region.valid P.prog = true
  head : code.cut.pc = region.head
  after : code.post.entry.pc = region.after
  root : code.cut.frames = []

theorem Reentry.settlement {P : Loaded} {W : Changes} (a : Reentry P W) {q : Nat}
    (h : LoopExit.Leaves P.prog a.region a.code.cut.pc q) : q = a.code.post.entry.pc :=
  (LoopExit.postdominates a.checked h).trans a.after.symm

/-- Synthesize from a loop head or from a call enclosing the walk.
    The bounded runner checks frame depth at the stop. The stop-call
    image used by keepBehind has a different calling convention. -/
def keepReentry (P : Loaded) (J : KindJob) (head : Nat)
    (headers : List (UInt64 × MemWidth) := []) (hoBase : UInt64 := 0x200004000) :
    Except String (Reentry P J.changes) := do
  let some c := LoopExit.atHead P.prog head | throw "no single exit in the outer function"
  if P.prog.version.manualStackFrameBump then throw "manual stack frames"
  let mut seen := Seen.new P.prog
  let mut stores : LoopExit.Stores := {}
  let mut samples := []
  let mut good := []
  for l in J.runs do
    let sys := solanaBuiltinSyscallHandler { vm := P.prog.cfg, sysvars := l.sysvars ++ J.sysvars }
    let n := l.units.toNat
    let q := l.state P.prog J.lims P.ro P.roAt
    let some start := comeTo P.prog sys head n q l.calls 0 0 | continue
    let some (out, dirty) := c.through P.prog sys (n - start.steps) start stores | continue
    let (next, .halt .ok _) := trace P.prog sys (n - out.steps) out.st seen out.calls | continue
    seen := next
    stores := dirty
    samples := (out.st, useOf P.prog sys (n - out.steps) out.st out.calls {}) :: samples
    good := (l, out) :: good
  if good.isEmpty then throw "no completed walk and settlement"
  let words := headers.filterMap fun (a,w) =>
    (commonOf (samples.map fun (q,_) => q.mem.load w a)).map fun v => (a,w,v)
  let E := LoopExit.widen (c.writes P.prog) stores (entryOf c.after samples.reverse) words
  let post ← lowerBehind P J head E { J.lims with facts := [], cut := none } seen good
  let k ← keepBefore P J post hoBase []
  if h : c.valid P.prog = true ∧ k.cut.pc = c.head ∧ k.post.entry.pc = c.after ∧ k.cut.frames = [] then
    return ⟨c,k,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else throw "inconsistent loop boundaries"

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.widened
#trjitt_verify_axioms Trjitt.Decompile.Kind.LoopExit.bin_widening
#trjitt_verify_axioms Trjitt.Decompile.Kind.keepReentry
#trjitt_verify_axioms Trjitt.Decompile.Kind.Reentry.settlement
