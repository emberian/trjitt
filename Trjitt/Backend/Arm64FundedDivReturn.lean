-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedDivPaths

/-! # The division body and the quotient and remainder wrappers -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Arm64FundedTrace

variable {p : VerifiedProgram} {f g : Nat} {m : GuestMem} {r : Regs}

theorem divmod_path (h : accepts p f mRows) (hz : zeroHi .divmod r) (hs : readZero p r m) :
    Path p f r m (route r.r2 r.r4).cu (finalRegs r (route r.r2 r.r4)) (memory p r m) := by
  have hb : r.r4 ≠ 0 := hz.2.2
  obtain ⟨x,y,head⟩ := to181 h r (saved p r m)
  by_cases hw : r.r2 > smearF 6 r.r4
  · have hn : r.r2 ≠ 0 := by
      change smearF 6 r.r4 < r.r2 at hw
      rw [UInt64.lt_iff_toNat_lt] at hw
      exact fun e => by rw [e] at hw; exact Nat.not_lt_zero _ hw
    rw [ite_eq_right hn] at head
    rw [route,ite_eq_left hw]
    exact first49 h r m hz.1 hz.2.1 (head (wide_path h r m x y hb hw))
  rw [route,ite_eq_right hw]
  by_cases lt : r.r2 < r.r4
  · rw [ite_eq_left lt]
    by_cases hn : r.r2 = 0
    · rw [ite_eq_left hn] at head ⊢
      exact first49 h r m hz.1 hz.2.1 (head (narrow_path h r _ x y hb hw
        (small_path h r m x y hb hs lt .zero (.inr rfl))))
    rw [ite_eq_right hn] at head ⊢
    exact first49 h r m hz.1 hz.2.1 (head (narrow_path h r _ x y hb hw
      (small_path h r m x y hb hs lt .small (.inl rfl))))
  have hn : r.r2 ≠ 0 := by
    intro e
    apply lt
    rw [e,UInt64.lt_iff_toNat_lt]
    exact Nat.pos_of_ne_zero (fun t => hb (UInt64.toNat_inj.mp t))
  rw [ite_eq_right hn] at head
  rw [ite_eq_right lt]
  exact first49 h r m hz.1 hz.2.1 (head (narrow_path h r _ x y hb hw (one_path h r m x y hb hs lt hw)))

def before (r : Regs) : Regs :=
  { r with
    r1 := r.r10 + sext32To64 (-4096), r2 := r.r1, r3 := r.r2, r4 := r.r3, r5 := r.r4 }

def inner (p : VerifiedProgram) (r : Regs) : Regs :=
  { before r with r10 := (before r).r10 + bump p }

def ReadBack (p : VerifiedProgram) (r : Regs) (m : GuestMem) : Prop :=
  let v := memory p (inner p r) m
  v.loadWithCfg p.cfg .b8 (ea r.r10 (-4096)) = some (quo r.r1 r.r3) ∧
  v.loadWithCfg p.cfg .b8 (ea r.r10 (-4088)) = some 0 ∧
  v.loadWithCfg p.cfg .b8 (ea r.r10 (-4080)) = some (rest r.r1 r.r3) ∧
  v.loadWithCfg p.cfg .b8 (ea r.r10 (-4072)) = some 0

def Div.entered (d : Div) (p : VerifiedProgram) (r : Regs) := if d.ptr then r else inner p r
def Div.result (d : Div) (r : Regs) :=
  let c := route (d.n r) (d.den r)
  if d.ptr then finalRegs r c else returned d c r

theorem reorder (h : accepts p f wRows) (r : Regs) (m : GuestMem) :
    Leg p f r m 6 (f+6) (before r) m := by
  intro k a b t
  refine go (a := 6) (b := k) (straight (row h 0 w0) (by decide) _ _) ?_
  simp only [out,w0,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  exact t

#trjitt_verify_axioms reorder

theorem before_eq (p : VerifiedProgram) (r : Regs) :
    (before r).set 10 ((before r).r10 + bump p) = inner p r := by
  exact Regs.set_10 _ _

#trjitt_verify_axioms before_eq

#trjitt_verify_axioms divmod_path
end Trjitt.Backend.Arm64FundedUdiv128
