import Trjitt.AxiomGate

/-! Ticket scheduling with private continuations. A scheduling quantum is one
deterministic guest action. Several independent quanta may be linearized in
either order. A transaction retains its tickets until its outermost exit. -/
namespace Trjitt.Gpu.Block

abbrev Accounts := Nat → Nat
abbrev ProgId := Nat
abbrev TxId := Nat

structure Frame where
  prog : ProgId
  pc : Nat := 0
  regs : Nat → Nat := fun _ => 0

inductive Action where
  | compute (next : Frame) (store : Option (Nat × Nat))
  | invoke (callee : Frame)
  | exit (r0 : Nat)
  | trap

structure Tx where
  readSet : List Nat
  writeSet : List Nat
  entry : Frame
  fuel : Nat
  issue : Frame → Accounts → Action

def reads (t : Tx) (k : Nat) := t.readSet.contains k || t.writeSet.contains k

def conflicts (a b : Tx) : Bool :=
  a.writeSet.any (reads b) || a.readSet.any b.writeSet.contains

structure VM where
  current : Frame
  stack : List Frame := []
  failed : Bool := false
  overlay : Nat → Option Nat := fun _ => none

abbrev Patch := Nat → Option Nat
def discard : Patch := fun _ => none

def restrict (t : Tx) (a : Accounts) : Accounts := fun k => if reads t k then a k else 0

def commit (t : Tx) (a : Accounts) (p : Patch) : Accounts :=
  fun k => if k ∈ t.writeSet then (p k).getD (a k) else a k

/-- The caller's next PC is saved at invocation. Inner errors propagate
through the enclosing transaction, including any prior successful CPI. -/
def issue (t : Tx) (a : Accounts) (v : VM) : Patch ⊕ VM :=
  match t.issue v.current (fun k => (v.overlay k).getD (a k)) with
  | .trap => .inl discard
  | .compute f none => .inr {v with current := f}
  | .compute f (some (k, x)) =>
    if k ∈ t.writeSet then
      .inr {v with current := f, overlay := fun i => if i = k then some x else v.overlay i}
    else .inl discard
  | .invoke f =>
    if v.stack.length < 4 then
      .inr {v with current := f, stack := {v.current with pc := v.current.pc+1} :: v.stack}
    else .inl discard
  | .exit r =>
    match v.stack with
    | [] => .inl (if v.failed || r != 0 then discard else v.overlay)
    | f :: fs => .inr {v with current := {f with regs := fun i => if i = 0 then r else f.regs i},
                               stack := fs, failed := v.failed || r != 0}

def run (t : Tx) (a : Accounts) : Nat → VM → Patch
  | 0, _ => discard
  | n+1, v => match issue t a v with
    | .inl p => p
    | .inr w => run t a n w

structure Job where
  id : TxId
  tx : Tx
  fuel : Nat
  vm : VM

def start (i : Nat) (t : Tx) : Job := ⟨i, t, t.fuel, {current := t.entry}⟩

def execTxSeqConsensus (a : Accounts) (t : Tx) :=
  commit t a (run t (restrict t a) t.fuel {current := t.entry})

def finish (a : Accounts) (j : Job) :=
  commit j.tx a (run j.tx (restrict j.tx a) j.fuel j.vm)

def predecessors (before : List Job) (j : Job) : List TxId :=
  (before.filter (fun i => conflicts i.tx j.tx)).map Job.id

def unresolvedDeps (before : List Job) (j : Job) := (predecessors before j).length

theorem release_ticket (l r : List Job) (i j : Job) :
    unresolvedDeps (l ++ i :: r) j =
      unresolvedDeps (l ++ r) j + if conflicts i.tx j.tx then 1 else 0 := by
  cases h : conflicts i.tx j.tx <;>
    simp [unresolvedDeps, predecessors, h] <;> omega

/-- Reconstruct the ready queues from the live, still ordered jobs.
Queue order is immaterial to a thief. Removing a job releases precisely
its outgoing tickets. Resuming changes only the destination program. -/
def ready (prior : List Job) : List Job → ProgId → List TxId
  | [], _ => []
  | j :: js, p =>
    let tail := ready (prior ++ [j]) js p
    if unresolvedDeps prior j = 0 ∧ j.vm.current.prog = p then j.id :: tail else tail

structure Grid where
  vramAccounts : Accounts
  pending : List Job

def queues (g : Grid) := ready [] g.pending

def boot : Nat → List Tx → List Job
  | _, [] => []
  | i, t :: ts => start i t :: boot (i+1) ts

def init (ts : List Tx) (a : Accounts) : Grid := ⟨a, boot 0 ts⟩

def advance (t : Tx) (a : Accounts) : Nat → VM → Patch ⊕ VM
  | 0, _ => .inl discard
  | _+1, v => issue t a v

def schedule (a : Accounts) (l : List Job) (j : Job) (r : List Job) : Grid :=
  match advance j.tx (restrict j.tx a) j.fuel j.vm with
  | .inl p => ⟨commit j.tx a p, l ++ r⟩
  | .inr w => ⟨a, l ++ {j with vm := w, fuel := j.fuel-1} :: r⟩

/-- Choose a live position in any program queue, including an arbitrary
continuation. Splitting at that position gives the earlier live tickets. -/
def pop (g : Grid) (pos : Nat) : Grid :=
  match g.pending.drop pos with
  | [] => g
  | j :: r =>
    let l := g.pending.take pos
    if unresolvedDeps l j = 0 ∧ j.id ∈ queues g j.vm.current.prog then
      schedule g.vramAccounts l j r
    else g

theorem discard_identity (t : Tx) (a : Accounts) : commit t a discard = a := by
  funext k
  simp [commit, discard]

theorem ready_member (prior l : List Job) (j : Job) (r : List Job)
    (h : unresolvedDeps (prior ++ l) j = 0) :
    j.id ∈ ready prior (l ++ j :: r) j.vm.current.prog := by
  induction l generalizing prior with
  | nil => simp [ready, show unresolvedDeps prior j = 0 by simpa using h]
  | cons i l ih =>
    have ht := ih (prior ++ [i]) (by simpa using h)
    rw [List.cons_append, ready]
    split
    · exact List.mem_cons_of_mem _ ht
    · exact ht

private theorem independent {i j : Tx} (h : conflicts i j = false) :
    (∀ k ∈ i.writeSet, reads j k = false) ∧ (∀ k ∈ j.writeSet, reads i k = false) := by
  simp [conflicts, List.any_eq_false, reads] at h ⊢
  exact ⟨h.1, fun k hk => ⟨fun hi => h.2 k hi hk, fun hi => (h.1 k hi).2 hk⟩⟩

private theorem unchanged {i j : Tx} (h : ∀ k ∈ i.writeSet, reads j k = false)
    (a : Accounts) (p : Patch) :
    restrict j (commit i a p) = restrict j a := by
  funext k
  by_cases hk : k ∈ i.writeSet
  · simp [restrict, h k hk]
  · simp [restrict, commit, hk]

private theorem commute (i j : Job) (h : conflicts i.tx j.tx = false) (a : Accounts) :
    finish (finish a i) j = finish (finish a j) i := by
  obtain ⟨hi, hj⟩ := independent h
  unfold finish
  rw [unchanged hi, unchanged hj]
  funext k
  by_cases hk : k ∈ i.tx.writeSet
  · have hn := hi k hk
    simp [reads] at hn
    simp [commit, hn.2]
  · simp [commit, hk]

private theorem across (l : List Job) (j : Job) (h : unresolvedDeps l j = 0)
    (a : Accounts) :
    finish (l.foldl finish a) j = l.foldl finish (finish a j) ∧
    restrict j.tx (l.foldl finish a) = restrict j.tx a := by
  induction l generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    cases he : conflicts i.tx j.tx
    · have ht : unresolvedDeps l j = 0 := by
        simpa [unresolvedDeps, predecessors, List.filter_cons, he] using h
      obtain ⟨hc, hu⟩ := ih ht (finish a i)
      exact ⟨hc.trans (congrArg (l.foldl finish) (commute i j he a)),
        hu.trans (unchanged (independent he).1 a _)⟩
    · simp [unresolvedDeps, predecessors, he] at h

def residual (g : Grid) := g.pending.foldl finish g.vramAccounts

private theorem unfold_run (j : Job) (a : Accounts) :
    run j.tx a j.fuel j.vm =
    match advance j.tx a j.fuel j.vm with
    | .inl p => p
    | .inr v => run j.tx a (j.fuel-1) v := by
  cases j.fuel <;> rfl

private theorem scheduled (l : List Job) (j : Job) (r : List Job)
    (a : Accounts) (h : unresolvedDeps l j = 0) :
    residual (schedule a l j r) = (l ++ j :: r).foldl finish a := by
  obtain ⟨hc, hu⟩ := across l j h a
  rw [List.foldl_append, List.foldl_cons]
  unfold schedule
  cases he : advance j.tx (restrict j.tx a) j.fuel j.vm with
  | inl p =>
    rw [hc]
    have hf : finish a j = commit j.tx a p := by
      unfold finish
      rw [unfold_run j, he]
    simp [residual, List.foldl_append, hf]
  | inr v =>
    simp only [residual, List.foldl_append, List.foldl_cons, finish, hu]
    rw [unfold_run j, he]

theorem pop_preserves (g : Grid) (pos : Nat) : residual (pop g pos) = residual g := by
  unfold pop
  split
  · rfl
  next j r hd =>
    dsimp only
    split
    next h =>
      rw [scheduled _ _ _ _ h.1, ← hd, List.take_append_drop]
      rfl
    next => rfl

private theorem initial (ts : List Tx) (a : Accounts) (i : Nat) :
    (boot i ts).foldl finish a = ts.foldl execTxSeqConsensus a := by
  induction ts generalizing i a with
  | nil => rfl
  | cons t ts ih => exact ih _ _

theorem megakernel_eq_seq_consensus (txs : List Tx) (a : Accounts) (picks : List Nat)
    (drained : (picks.foldl pop (init txs a)).pending = []) :
    (picks.foldl pop (init txs a)).vramAccounts = txs.foldl execTxSeqConsensus a := by
  have inv (g : Grid) : residual (picks.foldl pop g) = residual g := by
    clear drained
    induction picks generalizing g with
    | nil => rfl
    | cons i is ih => exact (ih (pop g i)).trans (pop_preserves g i)
  have result := (inv (init txs a)).trans (initial txs a 0)
  unfold residual at result
  rw [drained] at result
  exact result

/-- Even an empty budget needs one scheduling quantum to report a trap. -/
def remaining (g : Grid) := (g.pending.map fun j => j.fuel + 1).sum

private theorem first_progress (a : Accounts) (j : Job) (r : List Job) :
    remaining (pop ⟨a, j :: r⟩ 0) < remaining ⟨a, j :: r⟩ := by
  have hm : j.id ∈ queues ⟨a, j :: r⟩ j.vm.current.prog :=
    ready_member [] [] j r rfl
  have hp : pop ⟨a, j :: r⟩ 0 = schedule a [] j r := by
    simp [pop, hm, unresolvedDeps, predecessors]
  rw [hp]
  unfold schedule
  cases hf : j.fuel with
  | zero => simp [remaining, advance, hf]
  | succ n =>
    cases hs : issue j.tx (restrict j.tx a) j.vm <;>
      simp [remaining, advance, hf, hs] <;> omega

/-- Every block admits a draining schedule. This gives a constructive
fallback even if the general scheduler makes no fairness guarantee. -/
theorem drain (g : Grid) (n : Nat) (bound : remaining g ≤ n) :
    ((List.replicate n 0).foldl pop g).pending = [] := by
  induction n generalizing g with
  | zero =>
    rcases g with ⟨a, _ | ⟨j, r⟩⟩
    · rfl
    · simp [remaining] at bound
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    apply ih
    rcases g with ⟨a, _ | ⟨j, r⟩⟩
    · exact Nat.zero_le _
    · have := first_progress a j r
      omega

#trjitt_verify_axioms drain
#trjitt_verify_axioms megakernel_eq_seq_consensus

namespace Examples

/-- The deepest frame increments the pool. The middle frame may then fail. -/
def nested (fail : Bool) : Tx where
  readSet := []
  writeSet := [7]
  entry := {prog := 0}
  fuel := 6
  issue := fun f a =>
    if f.pc = 0 then
      if f.prog < 2 then .invoke {prog := f.prog+1}
      else .compute {f with pc := 1} (some (7, a 7 + 1))
    else .exit (if fail && f.prog == 1 then 1 else 0)

def chain := [nested false, nested true, nested false]
def afterSteps (n : Nat) := (List.replicate n 0).foldl pop (init chain (fun _ => 10))

theorem tickets :
    unresolvedDeps ((boot 0 chain).take 2) (start 2 (nested false)) = 2 ∧
    queues (afterSteps 0) 0 = [0] ∧ queues (afterSteps 2) 2 = [0] ∧
    queues (afterSteps 6) 0 = [1] ∧ queues (afterSteps 12) 0 = [2] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nested_rollback :
    (afterSteps 6).vramAccounts 7 = 11 ∧
    ((afterSteps 10).pending.head?.bind fun j => j.vm.overlay 7) = some 12 ∧
    (afterSteps 12).vramAccounts 7 = 11 ∧ (afterSteps 18).pending = [] ∧
    (afterSteps 18).vramAccounts 7 = 12 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Interleave two suspended jobs and let the younger job commit first. -/
def other : Tx := {nested false with writeSet := [8], issue := (fun f a =>
  if f.pc = 0 then .compute {f with pc := 1} (some (8, a 8 + 3)) else .exit 0)}

def interleaved : Grid :=
  [0, 1, 0, 1].foldl pop (init [nested false, other] (fun _ => 10))

theorem overtaking : interleaved.vramAccounts 8 = 13 ∧ interleaved.vramAccounts 7 = 10 ∧
    queues interleaved 2 = [0] ∧ ((List.replicate 4 0).foldl pop interleaved).pending = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms overtaking
#trjitt_verify_axioms tickets
#trjitt_verify_axioms nested_rollback
end Examples
end Trjitt.Gpu.Block
