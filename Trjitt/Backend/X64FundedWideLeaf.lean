-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedWideGuards

/-!
# From the test of the domain to a leaf

`wide_exec`: from the first byte the machine reaches either the end of the wide code with nothing changed but
RAX, RDX and the flags, or one of the four leaves with the estimate, the product and the carry in the registers that `host` names.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64.Wide
open ZellicX86 Trjitt.Sbpf Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Decompile.Udiv128
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Proofs Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64Adequacy Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64FundedMulti3.Native (Here guardJcc Code Block regsCode)
open Trjitt.Backend.X64FundedDiv64 hiding half start check select select_sound case_sound case? Certified

variable {p : Profile} {s t u : State} {endIp ip : Addr} {g g' : Gprs} {xs ys : List Byte}

-- values, not to be computed
attribute [local irreducible] X Y P PH Wide.s

/-! ## Estimate and product -/

def iDiv64 (p : Profile) (r : X64Reg) : RegInsn p :=
  .set2 (div64 r) rax rdx (fun g => BitVec.ofNat 64 ((g.get rax).toNat / (g.get r).toNat)) (fun g => BitVec.ofNat 64 ((g.get rax).toNat % (g.get r).toNat))
    (fun g => g.get rdx = 0 ∧ g.get r ≠ 0) (fun x ht hp hb => step_div64 p x r ht hp.1 hp.2 hb)

/-- `q` and `q d`. -/
structure Judged (b : Bool) (ρ : Nat → UInt64) (c : Bool) (s : State) (g : Gprs) : Prop extends Mid b s g where
  a : g.get rax = (P.den ρ).toBitVec
  cx : g.get rcx = (q.den ρ).toBitVec
  d : g.get rdx = ((PH c).den ρ).toBitVec

theorem mul_words {x y : BitVec 64} {a b : UInt64} (h : nat2 a b = x.toNat * y.toNat) :
    (x.setWidth 128 * y.setWidth 128).setWidth 64 = a.toBitVec ∧ (x.setWidth 128 * y.setWidth 128).extractLsb' 64 64 = b.toBitVec := by
  have hx := x.isLt; have hy := y.isLt
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hm : x.toNat * y.toNat < 2 ^ 128 := Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by decide)
  have e : (x.setWidth 128 * y.setWidth 128).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128), Nat.mod_eq_of_lt hm]
  unfold nat2 at h
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_setWidth, e, ← h]; change _ = a.toNat; omega
  · rw [BitVec.extractLsb'_toNat, e, ← h, Nat.shiftRight_eq_div_pow]; change _ = b.toNat; omega

theorem middle_exec {b : Bool} {ρ : Nat → UInt64} (V : Named ρ) (hd : Dom (ρ 3) (ρ 4)) (h4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b)))
    (T : Tested b s g (X.den ρ) (Y.den ρ)) (h : Here p s t endIp g (middle b ++ ys)) :
    ExecReach p t fun v => ∃ g, Judged b ρ (decide (P.den ρ < low.den ρ)) s g ∧ Here p s v endIp g ys := by
  have N := nums V hd
  have dn : dReg b ≠ rax ∧ dReg b ≠ rcx ∧ dReg b ≠ rdx ∧ dReg b ≠ dHigh b := by cases b <;> decide
  have sn : dHigh b ≠ rax ∧ dHigh b ≠ rcx ∧ dHigh b ≠ rdx := by cases b <;> decide
  unfold middle at h
  simp only [List.append_assoc] at h
  refine (Here.insn (iMov32ri p rdx 0) trivial h).trans fun v hv => ?_
  obtain ⟨g2, e2⟩ : ∃ x, x = g.set rdx 0 := ⟨_, rfl⟩
  replace hv := here_regs hv e2
  have c2 : g2.get rcx = (Y.den ρ).toBitVec := by rw [e2, gprs_get_set_ne _ (by decide)]; exact T.c
  have a2 : g2.get rax = (X.den ρ).toBitVec := by rw [e2, gprs_get_set_ne _ (by decide)]; exact T.a
  have hy : (Y.den ρ).toBitVec ≠ 0 := by
    intro e
    have := N.y0
    rw [show Y.den ρ = 0 from UInt64.toBitVec_inj.mp e] at this
    exact absurd this (by decide)
  refine (Here.insn (iDiv64 p rcx) ⟨by rw [e2, gprs_get_set_self], by rw [c2]; exact hy⟩ hv).trans fun v hv => ?_
  obtain ⟨g3, e3⟩ : ∃ x, x = (g2.set rax (BitVec.ofNat 64 ((g2.get rax).toNat / (g2.get rcx).toNat))).set rdx
    (BitVec.ofNat 64 ((g2.get rax).toNat % (g2.get rcx).toNat)) := ⟨_, rfl⟩
  replace hv := here_regs hv e3
  have a3 : g3.get rax = (q.den ρ).toBitVec := by
    rw [e3, gprs_get_set_ne _ (by decide), gprs_get_set_self, a2, c2]
    change _ = (ρ 22).toBitVec
    rw [V.q, V.x, V.y]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    change (X.den ρ).toNat / (Y.den ρ).toNat % 2 ^ 64 = (X.den ρ / Y.den ρ).toNat
    rw [UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (X.den ρ).toNat_lt)
  refine (Here.insn (iMov64rr p rcx rax) trivial hv).trans fun v hv => ?_
  obtain ⟨g4, e4⟩ : ∃ x, x = g3.set rcx (g3.get rax) := ⟨_, rfl⟩
  replace hv := here_regs hv e4
  refine (Here.insn (iMul64 p (dReg b)) trivial hv).mono fun v hv => ?_
  obtain ⟨g5, e5⟩ : ∃ x, x = (g4.set rax (((g4.get rax).setWidth 128 * (g4.get (dReg b)).setWidth 128).setWidth 64)).set rdx
    (((g4.get rax).setWidth 128 * (g4.get (dReg b)).setWidth 128).extractLsb' 64 64) := ⟨_, rfl⟩
  replace hv := here_regs hv e5
  have other (r : X64Reg) (r1 : r ≠ rax) (r2 : r ≠ rcx) (r3 : r ≠ rdx) : g4.get r = g.get r := by
    rw [e4, gprs_get_set_ne _ (Ne.symm r2), e3, gprs_get_set_ne _ (Ne.symm r3), gprs_get_set_ne _ (Ne.symm r1), e2,
      gprs_get_set_ne _ (Ne.symm r3)]
  have other5 (r : X64Reg) (r1 : r ≠ rax) (r2 : r ≠ rcx) (r3 : r ≠ rdx) : g5.get r = g.get r := by
    rw [e5, gprs_get_set_ne _ (Ne.symm r3), gprs_get_set_ne _ (Ne.symm r1), other r r1 r2 r3]
  have a4 : g4.get rax = (q.den ρ).toBitVec := by rw [e4, gprs_get_set_ne _ (by decide)]; exact a3
  have d4 : g4.get (dReg b) = (ρ 4).toBitVec := by
    rw [other _ dn.1 dn.2.1 dn.2.2.1, h4]; exact T.keep _ dn.1 dn.2.1 dn.2.2.1 dn.2.2.2
  obtain ⟨m1, m2⟩ := mul_words (x := g4.get rax) (y := g4.get (dReg b)) (by rw [a4, d4]; exact product V N rfl)
  refine ⟨g5, ⟨⟨fun r r1 r2 r3 r4 => (other5 r r1 r2 r3).trans (T.keep r r1 r2 r3 r4), (other5 _ sn.1 sn.2.1 sn.2.2).trans T.saved⟩, ?_, ?_, ?_⟩, hv⟩
  · rw [e5, gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact m1
  · rw [e5, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), e4, gprs_get_set_self]; exact a3
  · rw [e5, gprs_get_set_self]; exact m2

/-! ## The leaf -/

/-- What a leaf begins with. -/
structure AtLeaf (b : Bool) (ρ : Nat → UInt64) (c : Bool) (s : State) (g : Gprs) : Prop where
  keep : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ dHigh b → g.get r = s.cpu.gpr.get r
  a : g.get rax = (P.den ρ).toBitVec
  cx : g.get rcx = (q.den ρ).toBitVec
  d : g.get rdx = ((PH c).den ρ).toBitVec
  low : g.get (dHigh b) = (low.den ρ).toBitVec

/-- Which leaf it is. -/
def Is (ρ : Nat → UInt64) (equal c : Bool) : Prop :=
  decide (P.den ρ < low.den ρ) = c ∧ if equal then P.den ρ ≤ ρ 2 ∧ ρ 3 = (PH c).den ρ else ρ 2 < P.den ρ ∧ (PH c).den ρ < ρ 3

theorem pick_exec {b : Bool} {w : Cases} {bias d : Int32} {ρ : Nat → UInt64} {equal c : Bool} (V : Named ρ)
    (can : ∀ n, n ≤ (pick b w bias d equal ++ ys).length → ∀ a : Addr, a.add n = endIp → Addr.canonical p.feat.la57 a = true)
    (hc : decide (P.den ρ < low.den ρ) = c) (h4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b)))
    (J : Judged b ρ c s g) (h : Here p s t endIp g (pick b w bias d equal ++ ys)) :
    ExecReach p t fun v => ∃ g, AtLeaf b ρ c s g ∧
      Here p s v endIp g (part b w bias d equal c ++ (if c then ys else part b w bias d equal true ++ ys)) := by
  have dn : dReg b ≠ rax ∧ dReg b ≠ rcx ∧ dReg b ≠ rdx ∧ dReg b ≠ dHigh b := by cases b <;> decide
  have sn : dHigh b ≠ rax ∧ dHigh b ≠ rcx ∧ dHigh b ≠ rdx := by cases b <;> decide
  have eb : opsBytes 0 0 (carryOps b) = mov32ri (dHigh b) 0xFFFFFFFF ++ (alu64rr .and (dHigh b) (dReg b) ++ imul64rr (dHigh b) rcx) := by
    cases b <;> rfl
  have hlen : (part b w bias d equal true ++ ys).length ≤ (pick b w bias d equal ++ ys).length := by
    unfold pick; simp only [List.length_append]; omega
  unfold pick at h
  rw [eb] at h
  simp only [List.append_assoc] at h
  refine (Here.insn (iMov32ri p (dHigh b) 0xFFFFFFFF) trivial h).trans fun v hv => ?_
  obtain ⟨g2, e2⟩ : ∃ x, x = g.set (dHigh b) (((0xFFFFFFFF : UInt32).toBitVec).setWidth 64) := ⟨_, rfl⟩
  replace hv := here_regs hv e2
  refine (Here.insn (iAlu64rr p .and (by decide) (dHigh b) (dReg b)) trivial hv).trans fun v hv => ?_
  obtain ⟨g3, e3⟩ : ∃ x, x = g2.set (dHigh b) (g2.get (dHigh b) &&& g2.get (dReg b)) := ⟨_, rfl⟩
  replace hv := here_regs hv e3
  refine (Here.insn (iImul64rr p (dHigh b) rcx) trivial hv).trans fun v hv => ?_
  obtain ⟨g4, e4⟩ : ∃ x, x = g3.set (dHigh b) (g3.get (dHigh b) * g3.get rcx) := ⟨_, rfl⟩
  replace hv := here_regs hv e4
  have other (r : X64Reg) (h : r ≠ dHigh b) : g4.get r = g.get r := by
    rw [e4, gprs_get_set_ne _ (Ne.symm h), e3, gprs_get_set_ne _ (Ne.symm h), e2, gprs_get_set_ne _ (Ne.symm h)]
  have hS : g4.get (dHigh b) = (low.den ρ).toBitVec := by
    rw [e4, gprs_get_set_self, e3, gprs_get_set_self, gprs_get_set_ne _ sn.2.1, e2, gprs_get_set_self, gprs_get_set_ne _ (Ne.symm dn.2.2.2),
      gprs_get_set_ne _ sn.2.1, J.cx, J.keep _ dn.1 dn.2.1 dn.2.2.1 dn.2.2.2]
    change _ = (ρ 23).toBitVec
    rw [V.low, UInt64.and_comm, h4]
    rfl
  have L : AtLeaf b ρ c s g4 := ⟨fun r r1 r2 r3 r4 => (other r r4).trans (J.keep r r1 r2 r3 r4), (other _ (Ne.symm sn.1)).trans J.a,
    (other _ (Ne.symm sn.2.1)).trans J.cx, (other _ (Ne.symm sn.2.2)).trans J.d, hS⟩
  refine (fork hv (fun a ha => can _ hlen a ha) (flag_cmp64rr p .lt (by decide) (x := P.den ρ) (y := low.den ρ) L.a L.low)).mono ?_
  have hc' : evalJcc64 .lt (P.den ρ) (low.den ρ) = c := hc
  rintro v (⟨hb, hv⟩ | ⟨hb, hv⟩)
  · rw [hc'] at hb; subst hb
    exact ⟨g4, L, hv⟩
  · rw [hc'] at hb; subst hb
    exact ⟨g4, L, hv⟩

/-! ## The comparisons -/

/-- Every place at most `M` bytes before the end is a canonical address. -/
def Can (p : Profile) (endIp : Addr) (M : Nat) : Prop := ∀ n, n ≤ M → ∀ a : Addr, a.add n = endIp → Addr.canonical p.feat.la57 a = true

/-- What stands behind the code of an outcome of the first comparison. -/
def tail (b : Bool) (w : Cases) (bias d : Int32) (equal : Bool) : List Byte :=
  if equal then onBorrow b w bias d ++ restore b else restore b

/-- What stands behind a leaf. -/
def after (b : Bool) (w : Cases) (bias d : Int32) (equal c : Bool) : List Byte :=
  if c then tail b w bias d equal else part b w bias d equal true ++ tail b w bias d equal

def Outcome (p : Profile) (b : Bool) (w : Cases) (bias d : Int32) (ρ : Nat → UInt64) (s : State) (endIp : Addr) (v : State) : Prop :=
  Miss s v endIp ∨ ∃ equal c g, Is ρ equal c ∧ AtLeaf b ρ c s g ∧ Here p s v endIp g (part b w bias d equal c ++ after b w bias d equal c)

theorem judge_exec {b : Bool} {w : Cases} {bias d : Int32} {ρ : Nat → UInt64} {M : Nat} (V : Named ρ) (can : Can p endIp M)
    (hM : (judge b w bias d ++ restore b).length ≤ M) (hz : s.cpu.gpr.get (dHigh b) = 0)
    (h2 : ρ 2 = UInt64.ofBitVec (s.cpu.gpr.get (nReg b))) (h3 : ρ 3 = UInt64.ofBitVec (s.cpu.gpr.get (nHigh b)))
    (h4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b)))
    (J : Judged b ρ (decide (P.den ρ < low.den ρ)) s g) (h : Here p s t endIp g (judge b w bias d ++ restore b)) :
    ExecReach p t (Outcome p b w bias d ρ s endIp) := by
  have hN : g.get (nReg b) = (ρ 2).toBitVec := by rw [h2]; exact J.keep _ (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have hH : g.get (nHigh b) = (ρ 3).toBitVec := by rw [h3]; exact J.keep _ (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have back {v : State} (hv : Here p s v endIp g (restore b)) : ExecReach p v (Outcome p b w bias d ρ s endIp) :=
    (restore_exec J.toMid hz hv).mono fun _ m => .inl m
  have l1 : (pick b w bias d true ++ (onBorrow b w bias d ++ restore b)).length ≤ M := by
    refine Nat.le_trans ?_ hM; unfold judge onEqual; simp only [List.length_append]; omega
  have l2 : (pick b w bias d false ++ restore b).length ≤ M := by
    refine Nat.le_trans ?_ hM; unfold judge onBorrow; simp only [List.length_append]; omega
  have l3 : (onBorrow b w bias d ++ restore b).length ≤ M := Nat.le_trans (by simp only [List.length_append]; omega) l1
  have l4 : (restore b).length ≤ M := Nat.le_trans (by simp only [List.length_append]; omega) l2
  unfold judge at h
  simp only [List.append_assoc] at h
  refine (fork h (fun a ha => can _ l3 a ha) (flag_cmp64rr p .lt (by decide) hN J.a)).trans ?_
  rintro v (⟨hb, hv⟩ | ⟨hb, hv⟩)
  · have lt : ρ 2 < P.den ρ := of_decide_eq_true hb
    unfold onBorrow at hv
    simp only [List.append_assoc] at hv
    refine (fork hv (fun a ha => can _ l4 a ha) (flag_cmp64rr p .le (by decide) hH J.d)).trans ?_
    rintro v (⟨_, hv⟩ | ⟨hb, hv⟩)
    · exact back hv
    · have gt := UInt64.not_le.mp (of_decide_eq_false hb)
      refine (pick_exec V (fun n hn => can n (Nat.le_trans hn l2)) rfl h4 J hv).mono ?_
      rintro v ⟨g', L, hv⟩
      exact .inr ⟨false, _, g', ⟨rfl, lt, gt⟩, L, hv⟩
  · have le : P.den ρ ≤ ρ 2 := UInt64.not_lt.mp (of_decide_eq_false hb)
    unfold onEqual at hv
    simp only [List.append_assoc] at hv
    rw [← List.append_assoc (pick b w bias d true)] at hv
    refine (fork hv (fun a ha => can _ l4 a ha) (flag_cmp64rr p .ne (by decide) hH J.d)).trans ?_
    rintro v (⟨_, hv⟩ | ⟨hb, hv⟩)
    · exact back hv
    · have eq : ρ 3 = (PH (decide (P.den ρ < low.den ρ))).den ρ := by simpa [evalJcc64] using hb
      rw [List.append_assoc] at hv
      refine (pick_exec V (fun n hn => can n (Nat.le_trans hn l1)) rfl h4 J hv).mono ?_
      rintro v ⟨g', L, hv⟩
      exact .inr ⟨true, _, g', ⟨rfl, le, eq⟩, L, hv⟩

/-! ## The whole way -/

theorem dom_of {ρ : Nat → UInt64} (h0 : ρ 3 ≠ 0) (h1 : (ρ 3).toNat < 2 ^ 63) (h : Y.den ρ >>> 32 ≠ 0) : Dom (ρ 3) (ρ 4) := by
  obtain ⟨-, n2, n3⟩ := clzF_spec (ρ 3)
  obtain ⟨n4, n5⟩ := n3 h0
  have hc : 1 ≤ (clzF (ρ 3)).toNat := by
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt n5 h1)
    omega
  have hs : (64 - clzF (ρ 3)).toNat = 64 - (clzF (ρ 3)).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans n4 (by decide)))]; rfl
  have hy : (Y.den ρ).toNat = (ρ 4).toNat / 2 ^ (64 - (clzF (ρ 3)).toNat) := by
    rw [den_Y, shr_toNat, hs, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h0, ?_⟩
  rw [← hy]
  refine Nat.le_of_not_lt fun hlt => h (UInt64.toNat_inj.mp ?_)
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt hlt

structure Passed (b : Bool) (w : Cases) (g : Gprs) (depth : Nat) (fp : UInt64) (d : Int32) : Prop where
  cu : (w.bound : Int) ≤ g.r15.toInt
  depth : depth < 61
  ptr : b = false → g.rdi = fp.toBitVec + d.toBitVec.signExtend 64
  dHigh : g.get (dHigh b) = 0

theorem miss_of {x : BitVec 64} (h : StateAt s t ip (s.cpu.gpr.set rax x)) : Miss s t ip := ⟨x, s.cpu.gpr.rdx, h⟩

theorem core_exec {b : Bool} {w : Cases} {bias d : Int32} {ρ : Nat → UInt64} {M : Nat} {x : BitVec 64} (V : Named ρ) (can : Can p endIp M)
    (hM : (core b w bias d).length ≤ M) (hz : s.cpu.gpr.get (dHigh b) = 0)
    (h2 : ρ 2 = UInt64.ofBitVec (s.cpu.gpr.get (nReg b))) (h3 : ρ 3 = UInt64.ofBitVec (s.cpu.gpr.get (nHigh b)))
    (h4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b))) (hn : ρ 3 ≠ 0) (hs : (ρ 3).toNat < 2 ^ 63)
    (h : Here p s t endIp (s.cpu.gpr.set rax x) (core b w bias d)) :
    ExecReach p t fun v => Miss s v endIp ∨ (Dom (ρ 3) (ρ 4) ∧ Outcome p b w bias d ρ s endIp v) := by
  have l1 : (judge b w bias d ++ restore b).length ≤ M := by
    refine Nat.le_trans ?_ hM; unfold core; simp only [List.length_append]; omega
  have l2 : (restore b).length ≤ M := Nat.le_trans (by simp only [List.length_append]; omega) l1
  unfold core at h
  refine (front_exec h2 h3 h4 hn h).trans ?_
  rintro v ⟨g, T, hv⟩
  refine (fork hv (fun a ha => can _ l2 a ha) (flag_cmp64ri p .eq (by decide) 0 T.d)).trans ?_
  rintro v (⟨_, hv⟩ | ⟨hb, hv⟩)
  · exact (restore_exec T.toMid hz hv).mono fun _ m => .inl m
  · have hy : Y.den ρ >>> 32 ≠ 0 := by
      have : ¬ (Y.den ρ >>> 32 = sext32To64 0) := by simpa [evalJcc64] using hb
      exact this
    have D := dom_of hn hs hy
    rw [List.append_assoc] at hv
    refine (middle_exec V D h4 T hv).trans ?_
    rintro v ⟨g', J, hv⟩
    exact (judge_exec V can l1 hz h2 h3 h4 J hv).mono fun _ o => .inr ⟨D, o⟩

#trjitt_verify_axioms middle_exec
#trjitt_verify_axioms judge_exec
#trjitt_verify_axioms core_exec

end Trjitt.Backend.X64FundedDiv64.Wide
