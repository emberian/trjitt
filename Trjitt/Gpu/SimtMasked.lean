import Trjitt.SbpfSem
import Trjitt.AxiomGate

/-! Minimum-PC issue for independent VM states. The scheduler never inspects a
branch condition or assumes that a syscall preserves the program counter. -/
namespace Trjitt.Gpu
open Sbpf

structure Lane where
  state : VmState
  fuel : Nat
  result : Option ExitCode := none

abbrev Wave (W : Nat) := Fin W → Lane
variable {W : Nat} (p : VerifiedProgram) (sys : SyscallHandler)

def lanes (w : Wave W) (i : Fin W) := (w i).state
def active (w : Wave W) (i : Fin W) := (w i).result.isNone

def pcs (w : Wave W) :=
  ((List.finRange W).filter (active w)).map fun i => (lanes w i).pc

def minPc (w : Wave W) := (pcs w).min?.getD 0

def execMask (w : Wave W) (i : Fin W) :=
  active w i && decide ((lanes w i).pc = minPc w)

private theorem mem_pcs {w : Wave W} {k : Nat} :
    k ∈ pcs w ↔ ∃ i, active w i = true ∧ (lanes w i).pc = k := by
  simp [pcs, List.mem_finRange]

theorem minPc_spec {w : Wave W} (h : pcs w ≠ []) :
    (∃ i, execMask w i = true) ∧ ∀ i, active w i = true → minPc w ≤ (lanes w i).pc := by
  have hm : (pcs w).min? = some (minPc w) := by
    unfold minPc
    cases he : (pcs w).min? with
    | none => exact False.elim (h (List.min?_eq_none_iff.mp he))
    | some _ => rfl
  obtain ⟨mem, le⟩ := List.min?_eq_some_iff.mp hm
  obtain ⟨i, ha, hp⟩ := mem_pcs.mp mem
  exact ⟨⟨i, by simp [execMask, ha, hp]⟩, fun j hj => le _ (mem_pcs.mpr ⟨j, hj, rfl⟩)⟩

/-- The zero case is the external runFuel limit. VM CU is metered inside stepInsn. -/
def issue (pc : Nat) (l : Lane) : Lane :=
  match l.fuel with
  | 0 => ⟨l.state, 0, some .outOfCompute⟩
  | n+1 =>
    match stepInsn p sys { l.state with pc := pc } with
    | .cont s => ⟨s, n, none⟩
    | .halt c s => ⟨s, n, some c⟩

/-- One scalar fetch address for stepInsn, including on divergent back edges. -/
def stepWaveMinPc (w : Wave W) : Wave W :=
  let pc := minPc w
  fun i => if active w i && decide ((lanes w i).pc = pc) then issue p sys pc (w i) else w i

theorem step_at (w : Wave W) (i : Fin W) :
    stepWaveMinPc p sys w i =
      if execMask w i then issue p sys (w i).state.pc (w i) else w i := by
  change (if execMask w i then issue p sys (minPc w) (w i) else w i) = _
  split
  next h => rw [show minPc w = (w i).state.pc from
    (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).symm]
  next => rfl

/-- The issue mask justifies sharing one slot lookup. This also covers a
missing slot or the second half of an LDDW, without indexing out of bounds. -/
theorem uniform_fetch {w : Wave W} {i : Fin W} (h : execMask w i = true) :
    p.insns[(lanes w i).pc]? = p.insns[minPc w]? := by
  rw [show (lanes w i).pc = minPc w from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2]

theorem masked_stutter {w : Wave W} {i : Fin W} (h : execMask w i = false) :
    stepWaveMinPc p sys w i = w i := by
  simp [step_at, h]

/-- Count the possible synthetic final halt at zero interpreter fuel. -/
def remaining (l : Lane) := if l.result.isNone then l.fuel + 1 else 0
def budget (w : Wave W) := ((List.finRange W).map fun i => remaining (w i)).sum

private theorem sum_drop {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum ∧
    ((∃ i ∈ xs, f i < g i) → (xs.map f).sum < (xs.map g).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ⟨Nat.add_le_add (le x) ih.1, ?_⟩
    rintro ⟨i, hi, h⟩
    rcases List.mem_cons.mp hi with rfl | hx
    · exact Nat.add_lt_add_of_lt_of_le h ih.1
    · exact Nat.add_lt_add_of_le_of_lt (le x) (ih.2 ⟨_, hx, h⟩)

theorem budget_drop (w : Wave W) (h : pcs w ≠ []) :
    budget (stepWaveMinPc p sys w) < budget w := by
  have strict (i) (hi : execMask w i = true) :
      remaining (stepWaveMinPc p sys w i) < remaining (w i) := by
    rw [step_at, ite_eq_left hi]
    have ha := (Bool.and_eq_true_iff.mp hi).1
    unfold active at ha
    simp only [remaining, ha, ite_true]
    unfold issue
    split
    · simp
    · split <;> simp <;> omega
  obtain ⟨i, hi⟩ := (minPc_spec h).1
  refine (sum_drop (List.finRange W) (fun j => remaining (stepWaveMinPc p sys w j))
    (fun j => remaining (w j)) ?_).2 ⟨i, List.mem_finRange _, strict i hi⟩
  intro j
  by_cases hj : execMask w j = true
  · exact Nat.le_of_lt (strict j hj)
  · simp [step_at, hj]

def finish (w : Wave W) : Wave W :=
  if _h : pcs w = [] then w else finish (stepWaveMinPc p sys w)
termination_by budget w
decreasing_by exact budget_drop p sys w _h

def Lane.eval (l : Lane) : StepOutcome :=
  match l.result with
  | some c => .halt c l.state
  | none => runFuel p sys l.fuel l.state

private theorem eval_step (w : Wave W) (i) :
    Lane.eval p sys (stepWaveMinPc p sys w i) = Lane.eval p sys (w i) := by
  rw [step_at]
  split
  next h =>
    have ha := (Bool.and_eq_true_iff.mp h).1
    simp only [active, Option.isNone_iff_eq_none] at ha
    cases hf : (w i).fuel with
    | zero => simp [issue, Lane.eval, ha, hf, runFuel]
    | succ n =>
      simp only [issue, hf, Lane.eval, ha, runFuel]
      cases stepInsn p sys (w i).state <;> rfl
  next => rfl

theorem finish_spec (w : Wave W) (i) :
    active (finish p sys w) i = false ∧
    Lane.eval p sys (finish p sys w i) = Lane.eval p sys (w i) := by
  rw [finish]
  split
  next h =>
    refine ⟨?_, rfl⟩
    cases ha : active w i with
    | false => rfl
    | true =>
      have hm := (mem_pcs (w := w)).mpr ⟨i, ha, rfl⟩
      simp [h] at hm
  next h =>
    apply And.imp_right _ (finish_spec (stepWaveMinPc p sys w) i)
    exact fun he => he.trans (eval_step p sys w i)
termination_by budget w
decreasing_by exact budget_drop p sys w (by assumption)

def start (F : Nat) (init : Fin W → VmState) : Wave W := fun i => ⟨init i, F, none⟩

def runWaveMinPc (F : Nat) (init : Fin W → VmState) : Fin W → ExitCode × VmState :=
  let w := finish p sys (start F init)
  fun i => ((w i).result.getD .outOfCompute, (w i).state)

/-- No termination premise is needed to identify each final result. -/
theorem runWaveMinPc_equiv (F : Nat) (init : Fin W → VmState) (i : Fin W) :
    runFuel p sys F (init i) =
      .halt (runWaveMinPc p sys F init i).1 (runWaveMinPc p sys F init i).2 := by
  obtain ⟨ha, he⟩ := finish_spec p sys (start F init) i
  refine he.symm.trans ?_
  unfold active at ha
  cases hr : (finish p sys (start F init) i).result with
  | none => simp [hr] at ha
  | some c => simp [Lane.eval, runWaveMinPc, hr]

theorem runWaveMinPc_sound (F : Nat) (init : Fin W → VmState) (code : Fin W → ExitCode)
    (final : Fin W → VmState)
    (h : ∀ i, runFuel p sys F (init i) = .halt (code i) (final i)) :
    runWaveMinPc p sys F init = fun i => (code i, final i) := by
  funext i
  have eq := (runWaveMinPc_equiv p sys F init i).symm.trans (h i)
  exact Prod.ext (StepOutcome.halt.inj eq).1 (StepOutcome.halt.inj eq).2

/-- Either arm may contain further branches. Every intermediate PC must
be below the join, and the arm must complete before the external limit. -/
inductive ToJoin (join : Nat) : Lane → Prop where
  | here (s : VmState) (f : Nat) (atJoin : s.pc = join) : ToJoin join ⟨s, f, none⟩
  | more (s t : VmState) (n : Nat) (below : s.pc < join)
      (exec : stepInsn p sys s = .cont t) (rest : ToJoin join ⟨t, n, none⟩) :
      ToJoin join ⟨s, n+1, none⟩

inductive Prefix : Wave W → Wave W → Prop where
  | refl (w) : Prefix w w
  | step {w u} : Prefix (stepWaveMinPc p sys w) u → Prefix w u

theorem reconverges (join : Nat) (w : Wave W) (paths : ∀ i, ToJoin p sys join (w i)) :
    ∃ u, Prefix p sys w u ∧ ∀ i, (lanes u i).pc = join ∧ execMask u i = true := by
  have live (i) : active w i = true := by
    unfold active
    have pi := paths i
    generalize w i = l at pi ⊢
    cases pi <;> rfl
  have bound (i) : (lanes w i).pc ≤ join := by
    unfold lanes
    have pi := paths i
    generalize w i = l at pi ⊢
    cases pi with
    | here _ _ e => exact Nat.le_of_eq e
    | more _ _ _ lt _ _ => exact Nat.le_of_lt lt
  by_cases all : ∀ i, (lanes w i).pc = join
  · refine ⟨w, .refl _, fun i => ⟨all i, ?_⟩⟩
    have hn : pcs w ≠ [] := List.ne_nil_of_mem ((mem_pcs (w := w)).mpr ⟨i, live i, rfl⟩)
    obtain ⟨k, hk⟩ := (minPc_spec hn).1
    have eq : (lanes w k).pc = minPc w := of_decide_eq_true (Bool.and_eq_true_iff.mp hk).2
    rw [all k] at eq
    simp [execMask, live, all, eq]
  obtain ⟨i, hi⟩ := Classical.not_forall.mp all
  have hn : pcs w ≠ [] := List.ne_nil_of_mem ((mem_pcs (w := w)).mpr ⟨i, live i, rfl⟩)
  have lt := Nat.lt_of_le_of_lt ((minPc_spec hn).2 i (live i)) (Nat.lt_of_le_of_ne (bound i) hi)
  have nextPaths (k) : ToJoin p sys join (stepWaveMinPc p sys w k) := by
    rw [step_at]
    split
    next h =>
      have eq : (w k).state.pc = minPc w := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      have hlt : (w k).state.pc < join := eq ▸ lt
      clear eq
      have pk := paths k
      generalize w k = l at hlt pk ⊢
      cases pk with
      | here s _ e => exact False.elim ((Nat.ne_of_lt hlt) e)
      | more s t n _ e rest => simpa [issue, e] using rest
    next => exact paths k
  obtain ⟨u, pre, done⟩ := reconverges join (stepWaveMinPc p sys w) nextPaths
  exact ⟨u, .step pre, done⟩
termination_by budget w
decreasing_by apply budget_drop; assumption

/-- Starting just after the split, all lanes issue together at the join.
In particular no early arrival executes the join while another arm runs. -/
theorem diamond_reconverges (left right join : Nat) (order : left < right ∧ right < join)
    (w : Wave W) (arms : ∀ i, (lanes w i).pc = left ∨ (lanes w i).pc = right)
    (complete : ∀ i, (lanes w i).pc < join → ToJoin p sys join (w i)) :
    ∃ u, Prefix p sys w u ∧ ∀ i, (lanes u i).pc = join ∧ execMask u i = true := by
  apply reconverges
  intro i
  apply complete
  have := arms i
  omega

#trjitt_verify_axioms uniform_fetch
#trjitt_verify_axioms masked_stutter
#trjitt_verify_axioms budget_drop
#trjitt_verify_axioms runWaveMinPc_sound
#trjitt_verify_axioms diamond_reconverges

end Trjitt.Gpu
