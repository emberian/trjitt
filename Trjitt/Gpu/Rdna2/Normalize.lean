import Trjitt.Gpu.Rdna2.Sym

/-! Simplify a wave expression for one lane on an sBPF path. Local facts
never specialize a different lane. One true bit establishes ANY, while
one false bit leaves the original wave reduction opaque. -/
namespace Trjitt.Gpu.Rdna2
open Term

abbrev Facts := List (Term × Bool)
def Holds (env : WaveState) (i : Lane) (facts : Facts) : Prop :=
  ∀ p b, (p,b) ∈ facts → p.eval env i = flag b

def lookup (t : Term) : Facts → Term
  | [] => t
  | (p,b) :: ps => if t = p then .lit (flag b) else lookup t ps

theorem lookup_sound {env i ps} (h : Holds env i ps) (t : Term) :
    (lookup t ps).eval env i = t.eval env i := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    obtain ⟨p,b⟩ := x
    rw [lookup]
    split
    · subst t; exact (h p b (by simp)).symm
    · exact ih (fun u v hu => h u v (by simp [hu]))

def foldMux (x y z : Term) : Term :=
  match x with
  | .lit n => if n == 0 then z else y
  | _ => if y = z then y else mux x y z

theorem foldMux_sound (env : WaveState) (i : Lane) (x y z : Term) :
    (foldMux x y z).eval env i = Op.mux.apply (x.eval env i) (y.eval env i) (z.eval env i) 0 := by
  unfold foldMux
  split
  · split <;> simp_all [eval, Op.apply]
  · split
    · subst y; simp [Op.apply]
    · rfl

def foldWide (l h : Bool) (n x y d : Term) : Term :=
  if n = .lit 0 then (if h then y else x) else .app (.wide l h) n x y d

theorem foldWide_sound (env : WaveState) (i : Lane) (l h : Bool) (n x y d : Term) :
    (foldWide l h n x y d).eval env i =
      (Op.wide l h).apply (n.eval env i) (x.eval env i) (y.eval env i) (d.eval env i) := by
  unfold foldWide
  split
  · subst n; cases h <;> simp [Op.apply, eval, shift]
  · rfl

def foldOp (ps : Facts) (o : Op) (x y z d : Term) : Term :=
  match o with
  | .mux => foldMux x y z
  | .wide l h => foldWide l h x y z d
  | .pred c => lookup (.app (.pred c) x y z d) ps
  | .eq => if x = y then .lit 1 else .app o x y z d
  | _ => .app o x y z d

theorem foldOp_sound {env i ps} (h : Holds env i ps) (o : Op) (x y z d : Term) :
    (foldOp ps o x y z d).eval env i =
      o.apply (x.eval env i) (y.eval env i) (z.eval env i) (d.eval env i) := by
  unfold foldOp
  split
  · exact foldMux_sound ..
  · exact foldWide_sound ..
  · exact lookup_sound h _
  · split
    · subst x; simp [Op.apply, flag, eval]
    · rfl
  · rfl

def norm (ps : Facts) : Term → Term
  | .app o x y z d => foldOp ps o (norm ps x) (norm ps y) (norm ps z) (norm ps d)
  | .any v => if norm ps v = .lit 1 then .lit 1 else .any v
  | t => t

theorem norm_sound {env i ps} (h : Holds env i ps) (t : Term) :
    (norm ps t).eval env i = t.eval env i := by
  induction t with
  | app o x y z d ix iy iz id =>
    rw [norm, foldOp_sound h, ix, iy, iz, id]; rfl
  | any v ih =>
    rw [norm]
    split
    · rename_i hv
      rw [hv] at ih
      have hv' : anyBit (v.eval env) = true := by
        apply List.any_eq_true.mpr
        exact ⟨i, List.mem_finRange i, by rw [← ih]; rfl⟩
      simp [eval, hv', flag]
    · rfl
  | _ => rfl

end Trjitt.Gpu.Rdna2
