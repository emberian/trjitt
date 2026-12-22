import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecPrefix

/-!
# Abstract states of the static contract analysis (`Trjitt.Analysis`)

An abstract state is a concrete *template* `VmState` together with byte markers (`SlotSpec.Marks`)
on every register, stack, heap and input byte whose value is not fixed by the entry
precondition, and one marker set per saved call frame. It denotes every `VmState` that agrees
with the template wherever nothing is marked (`ARel`). Compute units are not part of the
relation.

The memory half of the relation is `SlotSpec.MemRel`, shared with the per-slot partial evaluator.
The frame half is new: a call may save callee-saved registers whose values are unknown.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- Which callee-saved registers of one saved frame may differ from the template. -/
structure FMark where
  m6 : Bool
  m7 : Bool
  m8 : Bool
  m9 : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Template state, markers, and per-frame markers. -/
structure AState where
  t  : VmState
  T  : Marks
  fm : Array FMark
  deriving Inhabited

/-- Same return pc and frame pointer; saved `r6..r9` equal unless marked. -/
structure FrameRel (m : FMark) (a t : CallFrame) : Prop where
  ret : a.returnPc = t.returnPc
  r10 : a.savedR10 = t.savedR10
  r6  : m.m6 = false → a.savedR6 = t.savedR6
  r7  : m.m7 = false → a.savedR7 = t.savedR7
  r8  : m.m8 = false → a.savedR8 = t.savedR8
  r9  : m.m9 = false → a.savedR9 = t.savedR9

/-- Call stacks of equal depth, related frame by frame. -/
structure FramesRel (fm : Array FMark) (sf tf : Array CallFrame) : Prop where
  size  : sf.size = tf.size
  msize : fm.size = tf.size
  rel   : ∀ i, i < tf.size → FrameRel fm[i]! sf[i]! tf[i]!

/-- The concrete state `s` is denoted by the abstract state `A`. -/
structure ARel (A : AState) (s : VmState) : Prop where
  pc     : s.pc = A.t.pc
  frames : FramesRel A.fm s.frames A.t.frames
  regs   : RegsRel A.T s.regs A.t.regs
  mem    : MemRel A.T s.mem A.t.mem

/-! ## Array helpers -/

theorem getElem!_push_lt {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat)
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by rw [Array.size_push]; omega), getElem!_pos xs i h]
  exact Array.getElem_push_lt h

theorem getElem!_push_eq {α : Type} [Inhabited α] (xs : Array α) (x : α) :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

theorem getElem!_pop {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (h : i < xs.size - 1) :
    (xs.pop)[i]! = xs[i]! := by
  rw [getElem!_pos xs.pop i (by rw [Array.size_pop]; exact h), getElem!_pos xs i (by omega)]
  exact Array.getElem_pop _

theorem back!_eq {α : Type} [Inhabited α] (xs : Array α) : xs.back! = xs[xs.size - 1]! := rfl

/-! ## Frame stack lemmas -/

theorem FramesRel.push {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf)
    (m : FMark) (a t : CallFrame) (hf : FrameRel m a t) :
    FramesRel (fm.push m) (sf.push a) (tf.push t) where
  size := by rw [Array.size_push, Array.size_push, h.size]
  msize := by rw [Array.size_push, Array.size_push, h.msize]
  rel := by
    intro i hi
    rw [Array.size_push] at hi
    by_cases hlt : i < tf.size
    · rw [getElem!_push_lt fm m i (by rw [h.msize]; exact hlt),
          getElem!_push_lt sf a i (by rw [h.size]; exact hlt), getElem!_push_lt tf t i hlt]
      exact h.rel i hlt
    · have hi' : i = tf.size := by omega
      subst hi'
      have e1 : (fm.push m)[tf.size]! = m := by rw [← h.msize]; exact getElem!_push_eq fm m
      have e2 : (sf.push a)[tf.size]! = a := by rw [← h.size]; exact getElem!_push_eq sf a
      rw [e1, e2, getElem!_push_eq tf t]
      exact hf

theorem FramesRel.back {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf)
    (hpos : 0 < tf.size) : FrameRel fm.back! sf.back! tf.back! := by
  rw [back!_eq, back!_eq, back!_eq, h.msize, h.size]
  exact h.rel (tf.size - 1) (by omega)

theorem FramesRel.pop {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf) :
    FramesRel fm.pop sf.pop tf.pop where
  size := by rw [Array.size_pop, Array.size_pop, h.size]
  msize := by rw [Array.size_pop, Array.size_pop, h.msize]
  rel := by
    intro i hi
    rw [Array.size_pop] at hi
    rw [getElem!_pop fm i (by rw [h.msize]; exact hi), getElem!_pop sf i (by rw [h.size]; exact hi),
        getElem!_pop tf i hi]
    exact h.rel i (by omega)

/-! ## Relation transport (the frame-aware counterparts of `SlotSpec.PrefixRel.*`) -/

/-- Move the template to `p`, keeping everything else. -/
def AState.jump (A : AState) (p : Nat) : AState := { A with t := { A.t with pc := p } }

theorem ARel.jump {A : AState} {s : VmState} (h : ARel A s) (c : Int64) (pS pT : Nat)
    (hp : pS = pT) :
    ARel (A.jump pT) { ({ s with cu := c } : VmState) with pc := pS } :=
  ⟨hp, h.frames, h.regs, h.mem⟩

theorem ARel.setReg_next {A : AState} {s : VmState} (h : ARel A s) (dst : Reg)
    (hd : dst.toNat < 11) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (c : Int64) (pS pT : Nat) (hp : pS = pT) :
    ARel { A with t := { A.t.setReg dst vt with pc := pT }, T := A.T.setReg dst x }
      { ({ s with cu := c } : VmState).setReg dst va with pc := pS } :=
  ⟨hp, h.frames, h.regs.set dst hd va vt x hv, h.mem.setReg dst x⟩

theorem ARel.store_next {A : AState} {s : VmState} (h : ARel A s)
    (T' : Marks) (hregs : T'.regs = A.T.regs) (ma mt : GuestMem) (hm : MemRel T' ma mt)
    (c : Int64) (pS pT : Nat) (hp : pS = pT) :
    ARel { A with t := { A.t with mem := mt, pc := pT }, T := T' }
      { ({ s with cu := c } : VmState) with mem := ma, pc := pS } :=
  ⟨hp, h.frames,
   ⟨h.regs.size, h.regs.wf, by rw [hregs]; exact h.regs.mkSize,
    fun r hr => h.regs.vals r (by simpa only [Marks.reg, hregs] using hr)⟩,
   hm⟩

theorem ARel.getReg_eq {A : AState} {s : VmState} (h : ARel A s) (r : Reg)
    (hr : A.T.reg r = false) : s.getReg r = A.t.getReg r :=
  h.regs.vals r hr

/-! ## Compute-unit arithmetic -/

theorem cu_pos (cu : Int64) (h : 1 ≤ cu.toInt) : ¬ cu ≤ 0 := by
  intro hle
  have h0 := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_ge_one {cu : Int64} (h : ¬ cu ≤ 0) : 1 ≤ cu.toInt := by
  have h0 : ¬ cu.toInt ≤ (0 : Int64).toInt := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_pred_toInt (cu : Int64) (h : 1 ≤ cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have hlt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_sub, h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end Trjitt.Analysis
