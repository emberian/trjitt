-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindLoopSandwich

/-!
# A checkpoint inside the invocation that received a prefix spill

A prefix compiled with `synthesizeCut` can spill a live return stack. Walk
from that exact head to a second checkpoint in the same invocation. A
nested call may pass the same PC. Once the selected invocation returns,
even an identical call from the same site must not be intercepted.

This interface returns the whole VM for a continuation. The native
stop-syscall ABI does not carry a stack and keeps its root restriction.
-/

namespace Trjitt.Decompile.Kind.CalledCut
open Sbpf

/-- The frames below this invocation are still present, outermost first. -/
def live (fs : Array CallFrame) (s : VmState) : Prop :=
  0 < fs.size ∧ fs.size ≤ s.frames.size ∧ s.frames.extract 0 fs.size = fs

instance (fs : Array CallFrame) (s : VmState) : Decidable (live fs s) := by
  unfold live
  infer_instance

/-- A declined post continues in the base image. A halt has already
    charged the last operation and must never execute it again. -/
inductive Out where
  | base (s : VmState)
  | post (s : VmState)
  | halt (c : ExitCode) (s : VmState)

def Out.resume (P : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) : Out → StepOutcome
  | .base s | .post s => runFuel P sys fuel s
  | .halt c s => .halt c s

/-- Check the entire intervening path. Looking at the two endpoints alone
    would miss an exit followed by a second call with identical saves. -/
def walk (P : VerifiedProgram) (sys : SyscallHandler) (fs : Array CallFrame) (E : Midway) :
    Nat → VmState → Out
  | n, s =>
    if live fs s then
      if s.pc = E.pc ∧ s.frames = fs then
        if E.holds s && decide (0 < s.cu) then .post s else .base s
      else match n with
        | 0 => .base s
        | n + 1 => match stepInsn P sys s with
          | .cont t => walk P sys fs E n t
          | .halt c z => .halt c z
    else .base s

variable {P : VerifiedProgram} {sys : SyscallHandler} {fs : Array CallFrame}
  {E : Midway} {p q : VmState} {n : Nat}

/-- Every state of this source path, including the endpoints, carries the
    original saved callers. No earlier step was a post in that invocation. -/
inductive Inside (P : VerifiedProgram) (sys : SyscallHandler) (fs : Array CallFrame)
    (E : Midway) : Nat → VmState → VmState → Prop where
  | here {s} : live fs s → Inside P sys fs E 0 s s
  | step {s t u k} : live fs s → ¬ (s.pc = E.pc ∧ s.frames = fs) →
      stepInsn P sys s = .cont t → Inside P sys fs E k t u → Inside P sys fs E (k+1) s u

theorem Inside.steps (h : Inside P sys fs E n p q) : Steps P sys n p q := by
  induction h with
  | here => exact .nil _
  | step _ _ first _ ih => exact .cons first ih

theorem walk_post (h : walk P sys fs E n p = .post q) :
    q.pc = E.pc ∧ q.frames = fs ∧ E.holds q = true ∧ 0 < q.cu ∧
      ∃ k, k ≤ n ∧ Inside P sys fs E k p q := by
  induction n generalizing p with
  | zero =>
    unfold walk at h
    split at h
    · rename_i hl
      split at h
      · rename_i hp
        split at h
        · rename_i ok
          cases h
          rw [Bool.and_eq_true, decide_eq_true_eq] at ok
          exact ⟨hp.1, hp.2, ok.1, ok.2, 0, Nat.le_refl _, .here hl⟩
        · cases h
      · cases h
    · cases h
  | succ n ih =>
    unfold walk at h
    split at h
    · rename_i hl
      split at h
      · rename_i hp
        split at h
        · rename_i ok
          cases h
          rw [Bool.and_eq_true, decide_eq_true_eq] at ok
          exact ⟨hp.1, hp.2, ok.1, ok.2, 0, Nat.zero_le _, .here hl⟩
        · cases h
      · rename_i away
        change (match stepInsn P sys p with
          | .cont t => walk P sys fs E n t
          | .halt c z => Out.halt c z) = Out.post q at h
        split at h
        · rename_i t he
          obtain ⟨a,b,c,d,k,hk,path⟩ := ih h
          exact ⟨a,b,c,d,k+1,Nat.succ_le_succ hk,.step hl away he path⟩
        · cases h
    · cases h

/-- Exact for arbitrary handler behavior, walk limits and suffix fuel.
    This includes the fault report and the whole memory, stack and meter. -/
theorem walk_exact (P : VerifiedProgram) (sys : SyscallHandler)
    (fs : Array CallFrame) (E : Midway) (n : Nat) (s : VmState) :
    ∃ k, k ≤ n ∧ ∀ e, runFuel P sys (k + e) s = (walk P sys fs E n s).resume P sys e := by
  induction n generalizing s with
  | zero =>
    unfold walk
    refine ⟨0, Nat.le_refl _, fun e => ?_⟩
    rw [Nat.zero_add]
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  | succ n ih =>
    unfold walk
    split
    · split
      · refine ⟨0, Nat.zero_le _, fun e => ?_⟩
        rw [Nat.zero_add]
        split <;> rfl
      · change ∃ k, k ≤ n+1 ∧ ∀ e, runFuel P sys (k+e) s = Out.resume P sys e
          (match stepInsn P sys s with
           | .cont t => walk P sys fs E n t
           | .halt c z => Out.halt c z)
        split
        · rename_i t he
          obtain ⟨k,hk,rest⟩ := ih t
          refine ⟨k+1, Nat.succ_le_succ hk, fun e => ?_⟩
          rw [Nat.add_right_comm, runFuel, he]
          exact rest e
        · rename_i c z he
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), fun e => ?_⟩
          rw [Nat.add_comm, runFuel, he] <;> rfl
    · exact ⟨0, Nat.zero_le _, fun e => by rw [Nat.zero_add]; rfl⟩

section
variable {L : Lims} {cut : HandoverCut} {C : CallSpec} (K : SynthCut P L cut C)

/-- The prefix runs on its own budget, with the source meter in r3. -/
def start (fuel : Nat) (s : VmState) : VmState :=
  { s with regs := #[0, 0x400000000, s.regs[2]!, s.cu.toUInt64, 0, 0, 0, 0, 0, 0, K.lay.fp]
           pc := K.code.entryPc, cu := fuel.toUInt64.toInt64, frames := #[] }

/-- Only a real nonempty spill transfers control. An early graph answer
    lacks a full VM, so this interface declines it too. -/
def enter (sys : SyscallHandler) (fuel : Nat) (s : VmState) : Option VmState :=
  match runFuel K.code (metered (veiled sys C.wide K.lay) K.lay.units) fuel (start K fuel s) with
  | .halt .ok z =>
    if z.getReg 0 = 1 ∧ z.mem.load .b8 cut.sentinelAddr = some handoverMagic then
      let y := cut.resume K.lay s z
      if 0 < y.frames.size then some y else none
    else none
  | _ => none

/-- On a prefix miss the base still has its original input. On a walk
    miss it receives the last exact checkpoint without repeating a step. -/
def run (sys : SyscallHandler) (E : Midway) (fuel limit : Nat) (s : VmState) : Out :=
  if cut.pc = E.pc then .base s else
  match enter K sys fuel s with
  | none => .base s
  | some y => walk P sys y.frames E limit y

variable {fuel limit : Nat} (hS : Obeys sys C) (hf : FaultsKept sys)
  (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) (hn : (fuel + 1) * nodeFuel < 2 ^ 62)
include hS hf hp hcu hn

theorem enter_exact {y : VmState} (h : enter K sys fuel p = some y) :
    y.pc = cut.pc ∧ 0 < y.frames.size ∧ ∃ j, Steps P sys j p y := by
  have hs : CodeStarts K.code K.lay p (start K fuel p) :=
    ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  unfold enter at h
  split at h
  · rename_i z he
    split at h
    · rename_i hit
      try dsimp only at h
      split at h
      · rename_i deep
        cases h
        obtain ⟨undo, pass⟩ := K.sound hS hp.begins hcu (hs.begins K.layOk hp) hn he
        rcases pass rfl hit.1 with ⟨early,_⟩ | ⟨j,t,steps,pc,endAt⟩
        · have magic := hit.2
          rw [early] at magic
          exact absurd magic (by decide)
        · refine ⟨rfl, deep, j, ?_⟩
          rw [endAt.resume_eq K.layOk K.aboveOk K.stackOk undo.1 hf steps pc]
          exact steps
      · cases h
    · cases h
  · cases h

/-- A successful post was reached by the compiled prefix and a nonempty
    source segment inside that invocation. All later execution agrees. -/
theorem run_post (h : run K sys E fuel limit p = .post q) :
    ∃ y j k, enter K sys fuel p = some y ∧ Steps P sys j p y ∧ y.pc = cut.pc ∧
      0 < y.frames.size ∧ 0 < k ∧ k ≤ limit ∧ Inside P sys y.frames E k y q ∧
      q.pc = E.pc ∧ q.frames = y.frames ∧ E.holds q = true ∧ 0 < q.cu ∧
      ∀ e, runFuel P sys (j + k + e) p = runFuel P sys e q := by
  unfold run at h
  split at h
  · cases h
  rename_i ne
  split at h
  · cases h
  rename_i y reached
  obtain ⟨pc,deep,j,pre⟩ := enter_exact K hS hf hp hcu hn reached
  obtain ⟨post,frames,holds,paid,k,bound,path⟩ := walk_post h
  refine ⟨y,j,k,reached,pre,pc,deep,?_,bound,path,post,frames,holds,paid,
    fun _ => (pre.trans path.steps).run⟩
  cases k with
  | zero =>
    have eq : y = q := by cases path; rfl
    exact False.elim (ne (pc.symm.trans ((congrArg VmState.pc eq).trans post)))
  | succ => exact Nat.succ_pos _

/-- All outcomes, including either fallback, early return and every fault. -/
theorem run_exact (E : Midway) (limit : Nat) :
    ∃ k, ∀ e, runFuel P sys (k + e) p = (run K sys E fuel limit p).resume P sys e := by
  unfold run
  split
  · exact ⟨0, fun e => by rw [Nat.zero_add]; rfl⟩
  split
  · exact ⟨0, fun e => by rw [Nat.zero_add]; rfl⟩
  rename_i y reached
  obtain ⟨_,_,j,pre⟩ := enter_exact K hS hf hp hcu hn reached
  obtain ⟨k,_,rest⟩ := walk_exact P sys y.frames E limit y
  exact ⟨j+k, fun e => by rw [Nat.add_assoc, pre.run, rest]⟩

end

#trjitt_verify_axioms walk_post
#trjitt_verify_axioms walk_exact
#trjitt_verify_axioms enter_exact
#trjitt_verify_axioms run_post
#trjitt_verify_axioms run_exact
end Trjitt.Decompile.Kind.CalledCut
