-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Host
import Trjitt.Backend.X64FundedDiv64Guards
import Trjitt.Backend.X64FundedWideCore

/-!
# The way to a leaf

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

/-- Nothing changed but RAX, RDX and the flags. -/
def Miss (s t : State) (ip : Addr) : Prop := ∃ x y, StateAt s t ip ((s.cpu.gpr.set rax x).set rdx y)

theorem gprs_ext {g g' : Gprs} (h : ∀ r : X64Reg, g.get r = g'.get r) : g = g' := by
  have a (i : Fin 16) := h i
  cases g; cases g'
  have h0 := a 0; have h1 := a 1; have h2 := a 2; have h3 := a 3; have h4 := a 4; have h5 := a 5; have h6 := a 6; have h7 := a 7
  have h8 := a 8; have h9 := a 9; have h10 := a 10; have h11 := a 11; have h12 := a 12; have h13 := a 13; have h14 := a 14; have h15 := a 15
  simp only [Gprs.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

theorem here_regs (h : Here p s t endIp g ys) (e : g' = g) : Here p s t endIp g' ys := e ▸ h

theorem here_code (c : Code p) (h : Here p s t endIp g (c.bytes ++ ys)) : ExecReach p t fun v => Here p s v endIp (c.run g) ys := by
  refine (ExecReach.of_steps (c.exec t h.kept.tf_false h.code.append_left)).mono ?_
  intro v hv
  rw [h.kept.gprs_eq] at hv
  exact h.drop hv

/-- Checked code without stores. -/
theorem here_ops (bias d : Int32) : ∀ (os : List Op) {t : State} {g : Gprs}, (∀ o ∈ os, ∀ c r, o ≠ .put c r) →
    Here p s t endIp g (opsBytes bias d os ++ ys) → ExecReach p t fun v => Here p s v endIp ((block p bias d os).finish g) ys := by
  intro os
  induction os with
  | nil => intro t g _ h; exact .refl h
  | cons o os ih =>
    intro t g ho h
    have hp := ho o List.mem_cons_self
    have e : opsBytes bias d (o :: os) ++ ys = (o.code p).bytes ++ (opsBytes bias d os ++ ys) := by
      rw [code_bytes bias d o hp]; exact List.append_assoc ..
    rw [e] at h
    refine (here_code _ h).trans fun v hv => ?_
    have eb : block p bias d (o :: os) = .math (o.code p) (block p bias d os) := by
      cases o <;> first | rfl | exact absurd rfl (hp _ _)
    rw [eb]
    exact ih (fun o h => ho o (List.mem_cons_of_mem _ h)) hv

/-! ## Up to the test of the domain -/

/-- Behind the save of RCX: what is kept, and where RCX waits. -/
structure Mid (b : Bool) (s : State) (g : Gprs) : Prop where
  keep : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ dHigh b → g.get r = s.cpu.gpr.get r
  saved : g.get (dHigh b) = s.cpu.gpr.get rcx

theorem restore_exec {b : Bool} (m : Mid b s g) (hz : s.cpu.gpr.get (dHigh b) = 0) (h : Here p s t endIp g (restore b)) :
    ExecReach p t fun v => Miss s v endIp := by
  refine (Here.insn (iMov64rr p rcx (dHigh b)) trivial h).trans fun u h => ?_
  rw [← List.append_nil (mov32ri (dHigh b) 0)] at h
  refine (Here.insn (iMov32ri p (dHigh b) 0) trivial h).mono fun v h => ?_
  have hr : v.cpu.rip = endIp := by have := h.dest; rwa [List.length_nil, addr_add_zero] at this
  have k := h.kept
  rw [hr] at k
  refine ⟨g.get rax, g.get rdx, ?_⟩
  have e : (iMov32ri p (dHigh b) 0).upd ((iMov64rr p rcx (dHigh b)).upd g) = (s.cpu.gpr.set rax (g.get rax)).set rdx (g.get rdx) := by
    refine gprs_ext fun r => ?_
    change ((g.set rcx (g.get (dHigh b))).set (dHigh b) (((0 : UInt32).toBitVec).setWidth 64)).get r = _
    by_cases h1 : r = dHigh b
    · subst h1
      rw [gprs_get_set_self]
      cases b <;> exact hz.symm
    rw [gprs_get_set_ne _ (Ne.symm h1)]
    by_cases h2 : r = rcx
    · subst h2; rw [gprs_get_set_self, m.saved]; rfl
    rw [gprs_get_set_ne _ (Ne.symm h2)]
    by_cases h3 : r = rdx
    · subst h3; rw [gprs_get_set_self]
    rw [gprs_get_set_ne _ (Ne.symm h3)]
    by_cases h4 : r = rax
    · subst h4; rw [gprs_get_set_self]
    rw [gprs_get_set_ne _ (Ne.symm h4)]
    exact m.keep r h4 h2 h3 h1
  rw [e] at k
  exact k

/-- The registers at the first instruction of `frontOps`, by name. -/
def frontHost (b : Bool) : Host where
  a := .var 13
  c := .var 12
  d := .var 14
  b := .var 10
  di := if b then n0 else OUT
  si := if b then n1 else n0
  r8 := if b then d0 else n1
  r9 := if b then .var 5 else d0
  r10 := if b then .var 11 else .var 5

def frontRho (b : Bool) (g : Gprs) : Nat → UInt64
  | 1 => UInt64.ofBitVec (g.get rdi)
  | 2 => UInt64.ofBitVec (g.get (nReg b))
  | 3 => UInt64.ofBitVec (g.get (nHigh b))
  | 4 => UInt64.ofBitVec (g.get (dReg b))
  | 5 => UInt64.ofBitVec (g.get (dHigh b))
  | 10 => UInt64.ofBitVec (g.get rbx)
  | 11 => UInt64.ofBitVec (g.get r10)
  | 12 => UInt64.ofBitVec (g.get rcx)
  | 13 => UInt64.ofBitVec (g.get rax)
  | 14 => UInt64.ofBitVec (g.get rdx)
  | _ => 0

theorem front_reads (b : Bool) (g : Gprs) : Reads (frontRho b g) (frontHost b) g := by
  intro r hr
  cases b <;> rcases work_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def frontFacts : Facts := [(.app1 .eqz n1, false)]

/-- `frontOps` up to the two halves of `X`. -/
def frontA (b : Bool) : List Op := (frontOps b).take 8

/-- What `frontA` leaves. -/
def frontEnd (b : Bool) : Host :=
  let h : Host := { frontHost b with a := mkShl n1 (mkNeg Wide.s), c := Wide.s, d := mkShr [] n0 Wide.s }
  h.set (dHigh b) (.var 12)

theorem front_sym (b : Bool) : symAll frontFacts (frontHost b) [] (frontA b) = some (frontEnd b, []) := by
  cases b <;> decide +kernel

theorem front_bytes (b : Bool) : opsBytes 0 0 (frontOps b) = opsBytes 0 0 (frontA b) ++ (alu64rr .or rax rdx ++ (mov64rr rdx (dReg b) ++
    (shift64cl .shr rdx ++ (mov64rr rcx rdx ++ shift64imm .shr rdx 32)))) := by
  cases b <;> rfl

/-- The state behind `frontOps`. -/
structure Tested (b : Bool) (s : State) (g : Gprs) (x y : UInt64) : Prop extends Mid b s g where
  a : g.get rax = x.toBitVec
  c : g.get rcx = y.toBitVec
  d : g.get rdx = (y >>> 32).toBitVec

-- values, not to be computed
attribute [local irreducible] X Y P PH Wide.s

theorem shift_right (x c : UInt64) : evalX64Shift .shr x.toBitVec ((c.toBitVec.setWidth 8).toNat % 64) = (x >>> (c &&& 63)).toBitVec := by
  rw [count_cl]
  apply BitVec.eq_of_toNat_eq
  refine (BitVec.toNat_ushiftRight _ _).trans (Eq.trans ?_ (UInt64.toNat_shiftRight _ _).symm)
  rw [and63_toNat, Nat.mod_mod]; rfl

theorem shr32_bits (y : UInt64) : evalX64Shift .shr y.toBitVec 32 = (y >>> 32).toBitVec := by
  have h := shift_right y 32
  rwa [show ((32 : UInt64).toBitVec.setWidth 8).toNat % 64 = 32 by decide, show (32 : UInt64) &&& 63 = 32 by decide] at h

theorem front_exec {b : Bool} {x0 : BitVec 64} {ρ : Nat → UInt64} (h2 : ρ 2 = UInt64.ofBitVec (s.cpu.gpr.get (nReg b)))
    (h3 : ρ 3 = UInt64.ofBitVec (s.cpu.gpr.get (nHigh b))) (h4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b))) (hn : ρ 3 ≠ 0)
    (h : Here p s t endIp (s.cpu.gpr.set rax x0) (opsBytes 0 0 (frontOps b) ++ ys)) :
    ExecReach p t fun v => ∃ g, Tested b s g (X.den ρ) (Y.den ρ) ∧ Here p s v endIp g ys := by
  let g0 := s.cpu.gpr.set rax x0
  rw [front_bytes, List.append_assoc] at h
  refine (here_ops 0 0 (frontA b) (by
    intro o ho c r e; subst e; cases b <;> simp [frontA, frontOps] at ho) h).trans fun v hv => ?_
  have k (r : X64Reg) (hr : r ≠ rax) : g0.get r = s.cpu.gpr.get r := get_rax_ne _ _ hr
  have e2 : frontRho b g0 2 = ρ 2 := by rw [h2]; exact congrArg UInt64.ofBitVec (k _ (nReg_ne b))
  have e3 : frontRho b g0 3 = ρ 3 := by rw [h3]; exact congrArg UInt64.ofBitVec (k _ (nHigh_ne b))
  have hF : Holds (frontRho b g0) frontFacts := by
    intro f hf
    simp only [frontFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    rw [eqz_den]
    exact decide_eq_false (by change frontRho b g0 3 ≠ 0; rw [e3]; exact hn)
  obtain ⟨a1, a2, -⟩ := ops_sound (p := p) hF 0 0 (front_sym b) (front_reads b g0)
  generalize (block p 0 0 (frontA b)).finish g0 = g1 at hv a1 a2
  have m : Mid b s g1 := by
    refine ⟨fun r r1 r2 r3 r4 => ?_, ?_⟩
    · by_cases hw : work r = true
      · refine (a1 r hw).trans ((?_ : _ = g0.get r).trans (k r r1))
        cases b <;> rcases work_cases r hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl r1 | exact absurd rfl r2 | exact absurd rfl r3 | exact absurd rfl r4 | rfl
      · exact (a2 r (Bool.eq_false_iff.mpr hw)).trans (k r r1)
    · refine (a1 (dHigh b) (by cases b <;> rfl)).trans ?_
      refine Eq.trans ?_ (k rcx (by decide))
      cases b <;> rfl
  have ha : g1.get rax = (ρ 3 <<< ((0 - (64 - clzF (ρ 3))) &&& 63)).toBitVec := by
    refine (a1 rax rfl).trans (congrArg UInt64.toBitVec ?_)
    rw [show (frontEnd b).get rax = mkShl n1 (mkNeg Wide.s) by cases b <;> rfl, den_mkShl, den_mkNeg, den_s, e3]
    exact congrArg (· <<< _) e3
  have hc : g1.get rcx = (64 - clzF (ρ 3)).toBitVec := by
    refine (a1 rcx rfl).trans (congrArg UInt64.toBitVec ?_)
    rw [show (frontEnd b).get rcx = Wide.s by cases b <;> rfl, den_s, e3]
  have hd : g1.get rdx = (ρ 2 >>> ((64 - clzF (ρ 3)) &&& 63)).toBitVec := by
    refine (a1 rdx rfl).trans (congrArg UInt64.toBitVec ?_)
    rw [show (frontEnd b).get rdx = mkShr [] n0 Wide.s by cases b <;> rfl, den_mkShr nil, den_s, e3]
    exact congrArg (· >>> _) e2
  simp only [List.append_assoc] at hv
  refine (Here.insn (iAlu64rr p .or (by decide) rax rdx) trivial hv).trans fun v hv => ?_
  obtain ⟨g2, e2'⟩ : ∃ x, x = g1.set rax (g1.get rax ||| g1.get rdx) := ⟨_, rfl⟩
  replace hv := here_regs hv e2'
  refine (Here.insn (iMov64rr p rdx (dReg b)) trivial hv).trans fun v hv => ?_
  obtain ⟨g3, e3'⟩ : ∃ x, x = g2.set rdx (g2.get (dReg b)) := ⟨_, rfl⟩
  replace hv := here_regs hv e3'
  refine (Here.insn (iShiftCl p .shr rdx) trivial hv).trans fun v hv => ?_
  obtain ⟨g4, e4'⟩ : ∃ x, x = g3.set rdx (evalX64Shift .shr (g3.get rdx) (((g3.get rcx).setWidth 8).toNat % 64)) := ⟨_, rfl⟩
  replace hv := here_regs hv e4'
  refine (Here.insn (iMov64rr p rcx rdx) trivial hv).trans fun v hv => ?_
  obtain ⟨g5, e5'⟩ : ∃ x, x = g4.set rcx (g4.get rdx) := ⟨_, rfl⟩
  replace hv := here_regs hv e5'
  refine (Here.insn (iShift64imm p .shr rdx 32) trivial hv).mono fun v hv => ?_
  obtain ⟨g6, e6'⟩ : ∃ x, x = g5.set rdx (evalX64Shift .shr (g5.get rdx) 32) := ⟨_, rfl⟩
  replace hv := here_regs hv e6'
  refine ⟨g6, ?_, hv⟩
  have dn : dReg b ≠ rax ∧ dReg b ≠ rcx ∧ dReg b ≠ rdx ∧ dReg b ≠ dHigh b := by cases b <;> decide
  have hD : g1.get (dReg b) = (ρ 4).toBitVec := by rw [h4]; exact m.keep _ dn.1 dn.2.1 dn.2.2.1 dn.2.2.2
  have hY : evalX64Shift .shr (g1.get (dReg b)) (((g1.get rcx).setWidth 8).toNat % 64) = (Y.den ρ).toBitVec := by
    rw [hD, hc, shift_right, den_Y]
  -- the registers, one after the other
  have q3 : g3.get rdx = g1.get (dReg b) := by rw [e3', gprs_get_set_self, e2', gprs_get_set_ne _ (Ne.symm dn.1)]
  have q3c : g3.get rcx = g1.get rcx := by rw [e3', gprs_get_set_ne _ (by decide), e2', gprs_get_set_ne _ (by decide)]
  have q4 : g4.get rdx = (Y.den ρ).toBitVec := by rw [e4', gprs_get_set_self, q3, q3c]; exact hY
  have q5 : g5.get rdx = (Y.den ρ).toBitVec := by rw [e5', gprs_get_set_ne _ (by decide)]; exact q4
  have other (r : X64Reg) (r1 : r ≠ rax) (r2 : r ≠ rcx) (r3 : r ≠ rdx) : g6.get r = g1.get r := by
    rw [e6', gprs_get_set_ne _ (Ne.symm r3), e5', gprs_get_set_ne _ (Ne.symm r2), e4', gprs_get_set_ne _ (Ne.symm r3), e3',
      gprs_get_set_ne _ (Ne.symm r3), e2', gprs_get_set_ne _ (Ne.symm r1)]
  refine ⟨⟨fun r r1 r2 r3 r4 => (other r r1 r2 r3).trans (m.keep r r1 r2 r3 r4), ?_⟩, ?_, ?_, ?_⟩
  · exact (other (dHigh b) (dHigh_ne b) (by cases b <;> decide) (by cases b <;> decide)).trans m.saved
  · rw [e6', gprs_get_set_ne _ (by decide), e5', gprs_get_set_ne _ (by decide), e4', gprs_get_set_ne _ (by decide), e3',
      gprs_get_set_ne _ (by decide), e2', gprs_get_set_self, ha, hd, den_X]
    exact UInt64.toBitVec_or .. |>.symm
  · rw [e6', gprs_get_set_ne _ (by decide), e5', gprs_get_set_self]; exact q4
  · rw [e6', gprs_get_set_self, q5]; exact shr32_bits _

#trjitt_verify_axioms front_exec
#trjitt_verify_axioms restore_exec

end Trjitt.Backend.X64FundedDiv64.Wide
