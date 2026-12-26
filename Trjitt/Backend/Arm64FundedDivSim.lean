-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedDivCode

/-! # A64 LNSym semantics for compiler-builtins -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim
open Arm64Cold hiding Regs
open Trjitt.Emit.Arm64Stepper Arm64Funded Arm64IsaLemmas Arm64Emit Arm64ExtStepper Arm64ProofBase
open Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 hiding Sy

def Kept (z u : Sy) := Same [1,2,3,4,5,6,12,13,14,15,16,17] z.G u.G

variable {z u : Sy} {r : Regs}

theorem args_kept (h : matchesArgs z r) (k : Preserves z u) : matchesArgs u r :=
  ⟨(k.1 2 (by decide)).trans h.1, (k.1 3 (by decide)).trans h.2.1,
   (k.1 4 (by decide)).trans h.2.2.1, (k.1 5 (by decide)).trans h.2.2.2.1,
   (k.1 6 (by decide)).trans h.2.2.2.2⟩

theorem weaken (k : Preserves z u) : Kept z u :=
  k.1.mono (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> decide)

def divOut (d : Div) (off : Nat) (c : Case) (r : Regs) (z : Sy) :=
  tuple (returned d c r) (z.G 12 - BitVec.ofNat 64 (d.cu c)) (stores d off r (z.G 20) z.M)

def shiftOut (d : Shift) (a : Span) (r : Regs) (z : Sy) :=
  tuple (shifted d a r) (z.G 12 - BitVec.ofNat 64 (d.cu a)) z.M

theorem setup_ok (d : Div) (off : Nat) (z : Sy) :
    pre (setup d off) z ∧ Kept z (exec (setup d off) z) := by
  cases d <;> constructor
  all_goals first | (unfold Kept; same; done) | repeat' constructor

theorem finish_ok (d : Div) (c : Case) (z : Sy) :
    pre (finish d c) z ∧ Kept z (exec (finish d c) z) := by
  cases d <;> cases c <;> constructor
  all_goals first | (unfold Kept; same; done) | repeat' constructor

theorem shift_ok (d : Shift) (a : Span) (z : Sy) :
    pre (shiftEnd d a) z ∧ Kept z (exec (shiftEnd d a) z) := by
  cases d <;> cases a <;> constructor
  all_goals first | (unfold Kept; same; done) | repeat' constructor

def pop (x : UInt64) := (m4 * pop3F (pop2F (pop1F x))) >>> (56 &&& 63)

def fillMask (v : BitVec 16) : V :=
  let a := BitVec.partInstall (0#2 ++ 0#4).toNat 16 v 0#64
  let b := a + (a <<< (16#6).toNat)
  b + (b <<< (32#6).toNat)

theorem masks : fillMask 0x5555 = m1.toBitVec ∧ fillMask 0x3333 = m2.toBitVec ∧
    fillMask 0x0f0f = m3.toBitVec ∧ fillMask 0x0101 = m4.toBitVec := by decide

def swar (x a b c d : V) : V :=
  let y := x - ((x >>> 1) &&& a)
  let w := (y &&& b) + ((y >>> 2) &&& b)
  let t := (w + (w >>> 4)) &&& c
  (d * t) >>> 56

set_option maxRecDepth 4096 in
theorem counted (z : Sy) : view (exec (finish .divmod .wide) z) =
    ⟨(pop (UInt64.ofBitVec (z.G 16 ^^^ (z.G 15 - 1))) + 64).toBitVec, z.G 2, z.G 14,
      z.G 13 * z.G 5, z.G 5, z.G 6, z.G 12 - 110,z.M⟩ := by
  change (⟨swar (z.G 16 ^^^ (z.G 15 - 1)) (fillMask 0x5555) (fillMask 0x3333)
    (fillMask 0x0f0f) (fillMask 0x0101) + 64, z.G 2, z.G 14,
    z.G 13 * z.G 5, z.G 5, z.G 6, z.G 12 - 110,z.M⟩ : Arm64Funded.View) = _
  rw [masks.1,masks.2.1,masks.2.2.1,masks.2.2.2]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem div_eval (d : Div) (off : Nat) (c : Case) (z : Sy) (r : Regs) :
    view (exec (finish d c) (exec (setup d off) (pin z r))) = divOut d off c r z := by
  cases d <;> cases c <;> first | (rw [counted]; rfl) | rfl

theorem shift_eval (d : Shift) (a : Span) (z : Sy) (r : Regs) :
    view (exec (shiftEnd d a) (exec start (pin z r))) = shiftOut d a r z := by
  cases d <;> cases a <;> first | rfl | skip
  all_goals
    have ll (x : UInt64) : x <<< (r.r3 &&& 63) = x <<< r.r3 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, and63_mod]
    have rr (x : UInt64) : x >>> (r.r3 &&& 63) = x >>> r.r3 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, and63_mod]
    first | (simp only [shiftOut,shifted,ll]; rfl) | (simp only [shiftOut,shifted,rr]; rfl)

theorem setup_cmp (d : Div) (off : Nat) (z : Sy) (r : Regs) :
    let t := exec (setup d off) (pin z r)
    t.F Cond.hi = some (decide (d.n r > smearF 6 (d.den r))) ∧
    ((cmpR 3 5).f t).F Cond.cc = some (decide (d.n r < d.den r)) ∧
    ((cmpI 3 0).f t).F Cond.eq = some (d.n r == 0) := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩

def DivGood (d : Div) (bound off : Nat) (z : Sy) (r : Regs) :=
  funded bound d.depth d.ptr off z.G ∧ zeroHi d r

def DivPost (d : Div) (bound off : Nat) (z : Sy) (r : Regs) (b : Bool) (v : Sy) : Prop :=
  if b then DivGood d bound off z r ∧
    view v = divOut d off (route (d.n r) (d.den r)) r z ∧ Kept z v
  else ¬DivGood d bound off z r ∧ Preserves z v

def ShiftPost (d : Shift) (bound : Nat) (z : Sy) (r : Regs) (b : Bool) (v : Sy) : Prop :=
  if b then funded bound 0 false 0 z.G ∧ view v = shiftOut d (span r.r3) r z ∧ Kept z v
  else ¬funded bound 0 false 0 z.G ∧ Preserves z v

theorem shift_correct (d : Shift) {bound : Nat} (hb : bound < 4096) (a : matchesArgs z r) :
    Meets (shiftCode d bound) z (ShiftPost d bound z r) := by
  apply guards hb (fun _ hk hn => ⟨hn,hk⟩)
  intro v hv hg
  have eq := pin_eq (args_kept a hv)
  let t := exec start v
  have leaf (s : Span) (F) (hs : span r.r3 = s) :
      Meets (.seq (shiftEnd d s) .done) {t with F} (ShiftPost d bound z r) := by
    have ⟨p,k⟩ := shift_ok d s {t with F}
    refine Meets.seq p ⟨trivial,hg,?_,Same.trans (weaken hv) (Same.trans ?_ k)⟩
    · have e := shift_eval d s v r
      rw [eq] at e
      change view (exec (shiftEnd d s) {t with F}) = _
      rw [hs,show shiftOut d s r z = shiftOut d s r v by
        unfold shiftOut; rw [hv.1 12 (by decide),hv.2]]
      cases d <;> cases s <;> exact e
    · same
  have h : t.F Cond.ne = some (r.r3 &&& 64 != 0) ∧
      ((cmpI 4 0).f t).F Cond.eq = some (r.r3 == 0) := by
    unfold t
    conv => lhs; lhs; lhs; rhs; rw [← eq]
    constructor
    · rfl
    · change some (UInt64.ofBitVec (v.G 4) == 0) = _
      rw [(args_kept a hv).2.2.1]
  refine Meets.seq ⟨trivial,trivial,trivial⟩ (Meets.fork h.1 ?_ ?_)
  · intro x
    refine Meets.seq ⟨trivial,trivial⟩ (Meets.fork h.2 ?_ ?_)
    · intro y
      exact leaf .cross _ (by simp only [span,x,y,Bool.false_eq_true,↓reduceIte])
    · intro y
      exact leaf .zero _ (by simp only [span,x,y,Bool.false_eq_true,↓reduceIte])
  · intro x
    exact leaf .high t.F (by simp only [span,x,↓reduceIte])

theorem check_ok (d : Div) {k : Block} {Q : Bool → Sy → Prop} (a : matchesArgs z r)
    (miss : ∀ u, u.G = z.G → u.M = z.M → ¬zeroHi d r → Q false u)
    (hit : ∀ u, u.G = z.G → u.M = z.M → zeroHi d r → Meets k u Q) :
    Meets (check d k) z Q := by
  have h :
      ((cmpI (if d.ptr then 4 else 3) 0).f z).F Cond.ne =
        some ((if d.ptr then r.r3 else r.r2) != 0) ∧
      ((cmpI (if d.ptr then 6 else 5) 0).f z).F Cond.ne =
        some ((if d.ptr then r.r5 else r.r4) != 0) ∧
      ((cmpI (if d.ptr then 5 else 4) 0).f z).F Cond.eq = some (d.den r == 0) := by
    rw [← pin_eq a]
    cases d <;> exact ⟨rfl,rfl,rfl⟩
  refine Meets.seq ⟨trivial,trivial⟩ (Meets.reject h.1 ?_ ?_)
  · intro x
    exact miss _ rfl rfl (fun he => by rw [he.1] at x; contradiction)
  intro x
  refine Meets.seq ⟨trivial,trivial⟩ (Meets.reject (b := (if d.ptr then r.r5 else r.r4) != 0) h.2.1 ?_ ?_)
  · intro y
    exact miss _ rfl rfl (fun he => by rw [he.2.1] at y; contradiction)
  intro y
  refine Meets.seq ⟨trivial,trivial⟩ (Meets.reject (b := d.den r == 0) h.2.2 ?_ ?_)
  · intro w
    exact miss _ rfl rfl (fun he => he.2.2 (eq_of_beq w))
  intro w
  exact hit _ rfl rfl ⟨by simpa using x,by simpa using y,by simpa using w⟩

theorem ignore_flags (d : Div) (c : Case) (z : Sy) (F) :
    view (exec (finish d c) {z with F}) = view (exec (finish d c) z) := by
  cases d <;> cases c <;> rfl
#trjitt_verify_axioms ignore_flags

set_option maxHeartbeats 900000 in
theorem div_correct (d : Div) {bound off : Nat} (hb : bound < 4096) (a : matchesArgs z r) :
    Meets (divCode d bound off) z (DivPost d bound off z r) := by
  apply guards hb (fun _ hk hn => ⟨fun h => hn h.1,hk⟩)
  intro u hu hg
  apply check_ok d (args_kept a hu)
  · intro v hv hm he
    exact ⟨fun h => he h.2,by unfold Preserves; rw [hv,hm]; exact hu⟩
  intro v hv hm he
  have keep : Preserves z v := by unfold Preserves; rw [hv,hm]; exact hu
  have eq := pin_eq (args_kept a keep)
  let t := exec (setup d off) v
  have ⟨pre0,k0⟩ := setup_ok d off v
  have leaf (c : Case) (F) (hc : route (d.n r) (d.den r) = c) :
      Meets (.seq (finish d c) .done) {t with F} (DivPost d bound off z r) := by
    have ⟨p,k⟩ := finish_ok d c {t with F}
    refine Meets.seq p ⟨trivial,⟨hg,he⟩,?_,Same.trans (weaken keep) (Same.trans k0 k)⟩
    have e := div_eval d off c v r
    rw [eq] at e
    change view (exec (finish d c) {t with F}) = _
    rw [hc,show divOut d off c r z = divOut d off c r v by
      unfold divOut; rw [keep.1 12 (by decide),keep.1 20 (by decide),keep.2]]
    exact (ignore_flags d c t F).trans e
  have h := setup_cmp d off v r
  rw [eq] at h
  refine Meets.seq pre0 (Meets.fork h.1 ?_ ?_)
  · intro x
    have less := of_decide_eq_false x
    refine Meets.seq ⟨trivial,trivial⟩ (Meets.fork h.2.1 ?_ ?_)
    · intro y
      exact leaf .one _ (by simp [route,less,of_decide_eq_false y])
    · intro y
      refine Meets.seq ⟨trivial,trivial⟩ (Meets.fork h.2.2 ?_ ?_)
      · intro w
        exact leaf .small _ (by simp [route,less,of_decide_eq_true y,ne_of_beq_false w])
      · intro w
        exact leaf .zero _ (by rw [route,ite_eq_right less,ite_eq_left (of_decide_eq_true y),
          ite_eq_left (eq_of_beq w)])
  · intro x
    exact leaf .wide t.F (by rw [route,ite_eq_left (of_decide_eq_true x)])

#trjitt_verify_axioms args_kept
#trjitt_verify_axioms weaken
#trjitt_verify_axioms setup_ok
#trjitt_verify_axioms finish_ok
#trjitt_verify_axioms shift_ok
#trjitt_verify_axioms masks
#trjitt_verify_axioms counted
#trjitt_verify_axioms div_eval
#trjitt_verify_axioms shift_eval
#trjitt_verify_axioms setup_cmp
#trjitt_verify_axioms shift_correct
#trjitt_verify_axioms check_ok
#trjitt_verify_axioms div_correct
end Trjitt.Backend.Arm64FundedUdiv128
