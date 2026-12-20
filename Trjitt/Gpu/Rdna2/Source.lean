import Trjitt.Gpu.Rdna2.Normalize
import Trjitt.SbpfSem

/-! Lower sBPF register operations to pairs of 32-bit expressions.
The proof uses the executable semantics' own arithmetic and comparisons. -/
namespace Trjitt.Gpu.Rdna2
open Sbpf Term

abbrev Pair := Term × Term
def val (w : WaveState) (i : Lane) (p : Pair) :=
  join64 (p.1.eval w i) (p.2.eval w i)

def arith (sub : Bool) (x y : Pair) : Pair :=
  let low (carry : Bool) := app (.arith sub carry) x.1 y.1 (.lit 0) (.lit 0)
  (low false, app (.arith sub false) x.2 y.2 (low true) (.lit 0))

def bitwise (op : Logic) (x y : Pair) : Pair :=
  (bin (.logic op) x.1 y.1, bin (.logic op) x.2 y.2)

def shifted (left : Bool) (x y : Pair) : Pair :=
  let limb h := app (.wide left h) y.1 x.1 x.2 (.lit 0)
  (limb false, limb true)

def comparePair (c : Cmp) (x y : Pair) := app (.pred c) x.1 x.2 y.1 y.2

def lowerAlu (x y : Pair) : AluOp → Option Pair
  | .mov => some y
  | .add => some (arith false x y)
  | .sub => some (arith true x y)
  | .and => some (bitwise .band x y)
  | .or => some (bitwise .bor x y)
  | .xor => some (bitwise .xor x y)
  | .lsh => some (shifted true x y)
  | .rsh => some (shifted false x y)
  | _ => none

def lowerCmp (x y : Pair) : JmpCond → Option Term
  | .eq => some (comparePair .eq x y)
  | .ne => some (comparePair .ne x y)
  | .ge => some (comparePair .ge x y)
  | .gt => some (comparePair .gt x y)
  | .le => some (comparePair .le x y)
  | .lt => some (comparePair .lt x y)
  | _ => none

@[simp] theorem flag_nonzero (b : Bool) : (flag b != 0) = b := by cases b <;> decide

theorem arith_sound (w : WaveState) (i : Lane) (s : Bool) (x y : Pair) :
    val w i (arith s x y) =
      if s then val w i x - val w i y else val w i x + val w i y := by
  cases s
  · have h := add_limbs (val w i x) (val w i y)
    simp only [val, hi_join, lo_join] at h
    simp only [arith, val, eval, Op.apply, Bool.false_eq_true, ↓reduceIte, flag_nonzero]
    exact h
  · have h := sub_limbs (val w i x) (val w i y)
    simp only [val, hi_join, lo_join] at h
    simp only [arith, val, eval, Op.apply, Bool.false_eq_true, ↓reduceIte, flag_nonzero]
    exact h

theorem bitwise_sound (w : WaveState) (i : Lane) (op : Logic) (x y : Pair) :
    val w i (bitwise op x y) = op.wide (val w i x) (val w i y) := by
  have h := logic_limbs op (val w i x) (val w i y)
  simp only [val, hi_join, lo_join] at h
  exact h

theorem shifted_sound (w : WaveState) (i : Lane) (left : Bool) (x y : Pair) :
    val w i (shifted left x y) = shift left (val w i x) (val w i y) := by
  have h := shift_lo left (val w i x) (val w i y)
  simp only [val, hi_join, lo_join] at h
  simp only [val, shifted, eval, Op.apply, Bool.false_eq_true, ↓reduceIte, join_split, h]

theorem lowerAlu_sound (w : WaveState) (i : Lane) (ver : Version) (op : AluOp)
    (x y z : Pair) (h : lowerAlu x y op = some z) :
    evalAlu64 ver op false (val w i x) (val w i y) = some (val w i z) := by
  cases op <;> simp only [lowerAlu, Option.some.injEq] at h <;> first
    | contradiction
    | subst z; simp [arith_sound, bitwise_sound, shifted_sound, evalAlu64, Logic.wide, shift]

theorem lowerCmp_sound (w : WaveState) (i : Lane) (c : JmpCond)
    (x y : Pair) (t : Term) (h : lowerCmp x y c = some t) :
    t.eval w i = flag (evalJcc64 c (val w i x) (val w i y)) := by
  cases c <;> simp only [lowerCmp, Option.some.injEq] at h <;> first
    | contradiction
    | subst t; rfl

end Trjitt.Gpu.Rdna2
