-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedDivReturn

/-! # The division body and the quotient and remainder wrappers -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Arm64FundedTrace

variable {p : VerifiedProgram} {f g : Nat} {m : GuestMem} {r : Regs}

theorem call_path {n : Nat} {v : GuestMem} {u a : Regs}
    (hw : accepts p f wRows) (hc : matchesAt p (f+6) [.callImm g])
    (body : Path p g (inner p r) m n u v)
    (tail : Path p (f+7) (back u (before r)) v 3 a v) : Path p f r m (n+10) a v := by
  have et : front p (f+6) (before r) m = .call g := by rw [front,(single hc).2]; rfl
  have z : Path p (f+6) (before r) m (n+3+1) a v := by
    refine Arm64FundedTrace.Path.call (f := g) (u := u) (v := v) (j := n) (k := 3) et ?_ tail
    rw [before_eq]
    exact body
  exact reorder hw r m z

def loaded (u : Regs) (x : UInt64) := { u with r1 := 0, r0 := x }

theorem reload (u : Regs) (rem : Bool) (x : UInt64)
    (hw : accepts p f wRows) (hf : matchesAt p (f+7) (w7 rem))
    (a : m.loadWithCfg p.cfg .b8 (ea u.r10 (if rem then -4080 else -4096)) = some x)
    (b : m.loadWithCfg p.cfg .b8 (ea u.r10 (if rem then -4072 else -4088)) = some 0) :
    Path p (f+7) u m 3 (loaded u x) m := by
  cases rem <;> refine go (a := 2) (b := 1) (straight hf (by decide) _ _) ?_
  all_goals
    apply close (row hw 9 w9)
    simp only [Bool.false_eq_true,↓reduceIte] at a b
    simp only [out,w7,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
      Bool.false_eq_true,↓reduceIte]
    rw [b,a]
    rfl

def reloaded (d : Div) (r : Regs) := if d == .rem then rest r.r1 r.r3 else quo r.r1 r.r3

theorem back_eq (u v r : Regs) (a : v.r6 = r.r6) (b : v.r7 = r.r7)
    (c : v.r8 = r.r8) (d : v.r9 = r.r9) (e : v.r10 = r.r10) : back u v = back u r := by
  unfold back
  rw [a,b,c,d,e]

#trjitt_verify_axioms back_eq

theorem back_before (u r : Regs) : back u (before r) = back u r := by
  cases r
  exact back_eq _ _ _ rfl rfl rfl rfl rfl

theorem inner_args (p : VerifiedProgram) (r : Regs) :
    (inner p r).r2 = r.r1 ∧ (inner p r).r3 = r.r2 ∧
    (inner p r).r4 = r.r3 ∧ (inner p r).r5 = r.r4 := by
  cases r
  exact ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms back_before
#trjitt_verify_axioms inner_args

theorem loaded_eq (d : Div) (hd : d.ptr = false) (r u : Regs) (c : Case)
    (a : u.r2 = r.r1) (b : u.r4 = r.r3) :
    loaded (back (finalRegs u c) (before r)) (reloaded d r) = returned d c r := by
  rw [back_before]
  cases d <;> first | contradiction | simp [loaded,back,finalRegs,returned,Div.n,Div.den,Div.ptr,
      a,b,reloaded]

#trjitt_verify_axioms loaded_eq

theorem reload_eq (p : VerifiedProgram) (d : Div) (hd : d.ptr = false) (r : Regs) :
    loaded (back (finalRegs (inner p r) (route r.r1 r.r3)) (before r)) (reloaded d r) =
      d.result r := by
  simp only [Div.result,Div.n,Div.den,hd,Bool.false_eq_true,↓reduceIte]
  exact loaded_eq d hd r (inner p r) _ (inner_args p r).1 (inner_args p r).2.2.1

#trjitt_verify_axioms call_path
#trjitt_verify_axioms reload
#trjitt_verify_axioms reload_eq

theorem sp_back (u r : Regs) : (back u (before r)).r10 = r.r10 := by
  cases r
  rfl

#trjitt_verify_axioms sp_back

theorem inside (d : Div) (hd : d.ptr = false) (hh : accepts p g mRows) (hz : zeroHi d r)
    (hs : readZero p (inner p r) m) :
    Path p g (inner p r) m (route r.r1 r.r3).cu
      (finalRegs (inner p r) (route r.r1 r.r3)) (memory p (inner p r) m) := by
  obtain ⟨n,h1,den,h2⟩ := inner_args p r
  have hi : zeroHi .divmod (inner p r) := by
    simp only [zeroHi,Div.den,hd,Bool.false_eq_true,↓reduceIte] at hz
    change (inner p r).r3 = 0 ∧ (inner p r).r5 = 0 ∧ (inner p r).r4 ≠ 0
    rw [h1,h2,den]
    exact hz
  have nested := divmod_path hh hi hs
  rw [n,den] at nested
  exact nested

#trjitt_verify_axioms inside

theorem back_path (d : Div) (hd : d.ptr = false) (hw : accepts p f wRows)
    (hf : matchesAt p (f+7) (w7 (d == .rem))) (hl : ReadBack p r m) (u : Regs) :
    Path p (f+7) (back u (before r)) (memory p (inner p r) m) 3
      (loaded (back u (before r)) (reloaded d r)) (memory p (inner p r) m) := by
  refine reload _ _ _ hw hf ?_ ?_
  · rw [sp_back]
    cases d
    · exact hl.1
    · exact hl.2.2.1
    · contradiction
  · rw [sp_back]
    cases d
    · exact hl.2.1
    · exact hl.2.2.2
    · contradiction

#trjitt_verify_axioms back_path

theorem wrapper (d : Div) (hd : d.ptr = false) (h : layout p f d g) (hz : zeroHi d r)
    (hs : readZero p (inner p r) m) (hl : ReadBack p r m) :
    Path p f r m (d.cu (route (d.n r) (d.den r))) (d.result r) (memory p (inner p r) m) := by
  simp only [layout,hd,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
  obtain ⟨hh,⟨hw,hc⟩,hf⟩ := h
  have nested := inside d hd hh hz hs
  simp only [Div.cu,Div.n,Div.den,hd,Bool.false_eq_true,↓reduceIte]
  refine call_path (u := finalRegs (inner p r) (route r.r1 r.r3)) hw hc nested ?_
  rw [← reload_eq p d hd r]
  exact back_path d hd hw hf hl _

#trjitt_verify_axioms wrapper
end Trjitt.Backend.Arm64FundedUdiv128
