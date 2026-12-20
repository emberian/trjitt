import Trjitt.Gpu.Rdna2.Semantics
import Trjitt.AxiomGate

namespace Trjitt.Gpu.Rdna2
open Term

abbrev SymWave := Wave Term
def denote (env : WaveState) (s : SymWave) : WaveState := fun k => (s k).eval env

def Term.subst (s : SymWave) : Term → Term
  | .var r => s r
  | .lit x => .lit x
  | .tid => .tid
  | .app o a b c d => .app o (a.subst s) (b.subst s) (c.subst s) (d.subst s)
  | .any v => .any (v.subst s)
  | .first v => .first (v.subst s)

@[simp] theorem eval_subst (env : WaveState) (s : SymWave) (t : Term) :
    (t.subst s).eval env = t.eval (denote env s) := by
  induction t <;> simp [Term.subst, Term.eval, *, denote]

def start (l : Layout) : SymWave
  | .v n => if n = 0 then .tid else .var (.v n)
  | .s n => if n = 2 then .lit l.setLo else .var (.s n)
  | .mask n => if n = 126 then .lit 1 else .var (.mask n)
  | .ok => .lit 1
  | .written _ => .lit 0
  | k => .var k

theorem denote_start (l : Layout) (b : Batch) (raw : Scratch) :
    denote (initial l b raw) (start l) = initial l b raw := by
  funext k i
  cases k <;> simp only [denote, start, initial, Term.eval] <;>
    first | rfl | split <;> simp_all [Term.eval, initial]

def sstep (l : Layout) (i : Inst) (s : SymWave) : SymWave := fun k => (effect l i k).subst s

/-- Merge on the *whole-wave* predicate. The saved mask, SCC, memory,
write evidence and faults all join along with the VGPRs. -/
def guardTerm (c : Cond) : Term :=
  match c with
  | .scc0 | .scc1 => .first (test c)
  | _ => test c

theorem guard_uniform (s : WaveState) (c : Cond) (i : Lane) :
    (guardTerm c).eval s i = (test c).eval s 0 := by cases c <;> rfl

def merge (c : Cond) (s fall : SymWave) : SymWave :=
  fun k => mux ((guardTerm c).subst s) (s k) (fall k)

theorem merge_sound (env : WaveState) (c : Cond) (s f : SymWave) :
    denote env (merge c s f) =
    if (test c).eval (denote env s) 0 == 0 then denote env f else denote env s := by
  funext k i
  change (mux _ _ _).eval env i = _
  simp only [mux, eval, eval_subst, guard_uniform, Op.apply]
  split <;> rfl

def srun (l : Layout) : Code → SymWave → SymWave
  | .stop, s => s
  | .next i rest, s => srun l rest (sstep l i s)
  | .skip cond body rest, s => srun l rest (merge cond s (srun l body s))

theorem srun_sound (env : WaveState) (l : Layout) (c : Code) (s : SymWave) :
    denote env (srun l c s) = Semantics.run l c (denote env s) := by
  induction c generalizing s with
  | stop => rfl
  | next i rest ih =>
    have stepEq : denote env (sstep l i s) = Semantics.step l i (denote env s) :=
      funext fun _ => eval_subst _ _ _
    rw [srun, ih, stepEq, Semantics.run]
  | skip cond body rest ihb ihr =>
    rw [srun, ihr, merge_sound, ihb, Semantics.run]

#trjitt_verify_axioms srun_sound
end Trjitt.Gpu.Rdna2
