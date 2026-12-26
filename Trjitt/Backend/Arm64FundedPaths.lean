-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedLayouts

/-! # Guest paths of the guarded compiler-builtins family -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Arm64FundedTrace

variable {p : VerifiedProgram} {i f j k n : Nat} {r u : Regs} {m v : GuestMem}

theorem branch {x : Insn} (h : matchesAt p i [x])
    (he : edge p i r m (some x) = .next j r m) (tail : Path p j r m n u v) :
    Path p i r m (n+1) u v := take h he tail

theorem jump {o : Int16} (h : matchesAt p i [.ja o])
    (he : jumpTargetPc i o = j) (tail : Path p j r m n u v) :
    Path p i r m (n+1) u v := branch h (by rw [← he]; rfl) tail

theorem jump_eq {a b : Nat} {o : Int16} (f : Nat) (h : (a : Int) + 1 + o.toInt = b) :
    jumpTargetPc (f+a) o = f+b := by
  unfold jumpTargetPc
  omega

theorem masked (x : UInt64) : (x &&& 63) &&& 63 = x &&& 63 := by
  apply UInt64.toNat_inj.mp
  rw [and63_toNat, and63_mod, and63_toNat]

theorem close (h : matchesAt p i [.exit]) (e : (r,m) = (u,v)) :
    Path p i r m 1 u v := by
  cases e
  exact Arm64FundedTrace.Path.exit (single h)

set_option maxHeartbeats 500000 in
theorem left_path (h : accepts p f lRows) (r : Regs) (m : GuestMem) :
    Path p f r m (Shift.left.cu (span r.r3)) (shifted .left (span r.r3) r) m := by
  have s : Leg p f r m 3 (f+3) (out p l0 r m).1 m := straight (row h 0 l0) (by decide) r m
  have x : ∀ (n : Nat) (u : Regs), Path p (f+4) (out p l0 r m).1 m n u m →
      (r.r3 &&& 64 != 0) = false → Path p f r m (n+4) u m := by
    intro n u t e
    refine go (a := 3) (b := n+1) s (branch (j := f+4) (row h 3 l3) ?_ t)
    change Edge.next (if (r.r3 &&& 64 != 0) then jumpTargetPc (f+3) 11 else f+4) _ _ = _
    rw [e]; rfl
  by_cases a : (r.r3 &&& 64 != 0) = true
  · rw [span,ite_eq_left a]
    refine go s (branch (j := f+15) (row h 3 l3) ?_
      (go (straight (row h 15 l15) (by decide) _ _)
        (go (straight (row h 19 l19) (by decide) _ _) ?_)))
    · change Edge.next (if (r.r3 &&& 64 != 0) then jumpTargetPc (f+3) 11 else f+4) _ _ = _
      rw [ite_eq_left a,jump_eq f (b := 15) (by decide)]
    · apply close (row h 20 l20)
      simp only [out,l19,l15,l0,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some,
        show sext32To64 63 = 63 from rfl,masked]
      rfl
  rw [span,ite_eq_right a]
  have ha := Bool.eq_false_iff.mpr a
  by_cases b : (r.r3 == 0) = true
  · rw [ite_eq_left b]
    refine x 3 _ (branch (j := f+19) (row h 4 l4) ?_
      (go (straight (row h 19 l19) (by decide) _ _) ?_)) ha
    · change Edge.next (if r.r3 == 0 then jumpTargetPc (f+4) 14 else f+5) _ _ = _
      rw [ite_eq_left b,jump_eq f (b := 19) (by decide)]
    · exact Path.exit (single (row h 20 l20))
  rw [ite_eq_right b]
  refine x 13 _ (branch (j := f+5) (row h 4 l4) ?_
    (go (straight (row h 5 l5) (by decide) _ _)
      (jump (row h 14 l14) (jump_eq f (a := 14) (o := 4) (b := 19) (by decide))
        (go (straight (row h 19 l19) (by decide) _ _) ?_)))) ha
  · change Edge.next (if r.r3 == 0 then jumpTargetPc (f+4) 14 else f+5) _ _ = _
    rw [ite_eq_right b]
  · apply close (row h 20 l20)
    simp only [out,l19,l5,l0,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some,
      show sext32To64 63 = 63 from rfl,masked]
    rfl

set_option maxHeartbeats 500000 in
theorem right_path (h : accepts p f rRows) (r : Regs) (m : GuestMem) :
    Path p f r m (Shift.right.cu (span r.r3)) (shifted .right (span r.r3) r) m := by
  have s : Leg p f r m 3 (f+3) (out p r0 r m).1 m := straight (row h 0 r0) (by decide) r m
  have x : ∀ (n : Nat) (u : Regs), Path p (f+4) (out p r0 r m).1 m n u m →
      (r.r3 &&& 64 != 0) = false → Path p f r m (n+4) u m := by
    intro n u t e
    refine go (a := 3) (b := n+1) s (branch (j := f+4) (row h 3 r3) ?_ t)
    change Edge.next (if (r.r3 &&& 64 != 0) then jumpTargetPc (f+3) 12 else f+4) _ _ = _
    rw [e]; rfl
  by_cases a : (r.r3 &&& 64 != 0) = true
  · rw [span,ite_eq_left a]
    refine go s (branch (j := f+16) (row h 3 r3) ?_
      (go (straight (row h 16 r16) (by decide) _ _)
        (go (straight (row h 20 r20) (by decide) _ _) ?_)))
    · change Edge.next (if (r.r3 &&& 64 != 0) then jumpTargetPc (f+3) 12 else f+4) _ _ = _
      rw [ite_eq_left a,jump_eq f (b := 16) (by decide)]
    · apply close (row h 21 r21)
      simp only [out,r20,r16,r0,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some,
        show sext32To64 63 = 63 from rfl,masked]
      rfl
  rw [span,ite_eq_right a]
  have ha := Bool.eq_false_iff.mpr a
  by_cases b : (r.r3 == 0) = true
  · rw [ite_eq_left b]
    refine x 3 _ (branch (j := f+20) (row h 4 r4) ?_
      (go (straight (row h 20 r20) (by decide) _ _) ?_)) ha
    · change Edge.next (if r.r3 == 0 then jumpTargetPc (f+4) 15 else f+5) _ _ = _
      rw [ite_eq_left b,jump_eq f (b := 20) (by decide)]
    · exact Path.exit (single (row h 21 r21))
  rw [ite_eq_right b]
  refine x 14 _ (branch (j := f+5) (row h 4 r4) ?_
    (go (straight (row h 5 r5) (by decide) _ _)
      (jump (row h 15 r15) (jump_eq f (a := 15) (o := 4) (b := 20) (by decide))
        (go (straight (row h 20 r20) (by decide) _ _) ?_)))) ha
  · change Edge.next (if r.r3 == 0 then jumpTargetPc (f+4) 15 else f+5) _ _ = _
    rw [ite_eq_right b]
  · apply close (row h 21 r21)
    simp only [out,r20,r5,r0,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some,
      show sext32To64 63 = 63 from rfl,masked]
    rfl

#trjitt_verify_axioms right_path
#trjitt_verify_axioms close
#trjitt_verify_axioms masked
#trjitt_verify_axioms branch
#trjitt_verify_axioms jump
#trjitt_verify_axioms jump_eq
#trjitt_verify_axioms left_path

end Trjitt.Backend.Arm64FundedUdiv128
