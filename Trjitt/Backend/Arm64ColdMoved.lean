-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Live

/-!
# The invariant between slots, across code that computes in the temporaries and the window registers

`Live.moved`: such code changes the guest's registers and meter, and nothing the invariant reads.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

set_option autoImplicit false

/-- `s` with the registers of `l` as `u` has them. -/
def take (u : ArmState) (l : List (BitVec 5)) (s : ArmState) : ArmState := l.foldl (fun x rn => w (.GPR rn) (r (.GPR rn) u) x) s

theorem take_spec (u : ArmState) : ∀ (l : List (BitVec 5)) (s : ArmState), (take u l s).program = s.program ∧ (take u l s).mem = s.mem ∧ r .ERR (take u l s) = r .ERR s ∧ r .PC (take u l s) = r .PC s ∧
    ∀ rn, r (.GPR rn) (take u l s) = if rn ∈ l then r (.GPR rn) u else r (.GPR rn) s
  | [], s => ⟨rfl, rfl, rfl, rfl, fun rn => by rw [ite_eq_right List.not_mem_nil]; rfl⟩
  | a :: l, s => by
    obtain ⟨h1, h2, h3, h5, h4⟩ := take_spec u l (w (.GPR a) (r (.GPR a) u) s)
    refine ⟨h1.trans (by simp only [w_program]), h2.trans (by simp only [ArmState.mem_w_eq_mem]), h3.trans (r_of_w_different (by simp)), h5.trans (r_of_w_different (by simp)), fun rn => (h4 rn).trans ?_⟩
    by_cases hl : rn ∈ l
    · rw [ite_eq_left hl, ite_eq_left (List.mem_cons_of_mem _ hl)]
    · rw [ite_eq_right hl]
      by_cases e : rn = a
      · subst e; rw [ite_eq_left List.mem_cons_self]; exact r_of_w_same
      · rw [ite_eq_right (fun h => (List.mem_cons.mp h).elim e hl)]; exact r_of_w_different (by simp [e])

/-- The registers a slot may write, and the two that hold windows. -/
abbrev slotRegs : List (BitVec 5) := [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 12#5, 13#5, 14#5, 15#5]

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {base sp ra fb : BitVec 64}

theorem Live.moved {st st' : PackedIrState} {n n' i j : Nat} {s u : ArmState} (L : Live ir plan env base sp ra fb st n i s) (ha : AtWord base (image ir plan) j u) (hm : u.mem = s.mem)
    (hg : ∀ rn, rn ∉ slotRegs → rn ≠ 16#5 → rn ≠ 17#5 → r (.GPR rn) u = r (.GPR rn) s) (hb : Boundary u st' n')
    (h1 : st'.vm.mem = st.vm.mem) (h2 : st'.vm.frames = st.vm.frames) (h3 : st'.vm.getReg 10 = st.vm.getReg 10) (hz : st'.vm.regs.size = st.vm.regs.size) (hc : st'.coldMidBlock = false) :
    Live ir plan env base sp ra fb st' n' j u := by
  obtain ⟨p, m, e, c, g⟩ := take_spec u slotRegs (w .PC (wordAddr base j) s)
  generalize take u slotRegs (w .PC (wordAddr base j) s) = v at p m e c g
  have p : v.program = s.program := p.trans (by simp only [w_program])
  have m : v.mem = s.mem := m.trans (by simp only [ArmState.mem_w_eq_mem])
  have e : r .ERR v = .None := (e.trans (r_of_w_different (by simp))).trans L.rel.1
  have g0 : ∀ rn, rn ∉ slotRegs → r (.GPR rn) v = r (.GPR rn) s := fun rn h => by rw [g rn, ite_eq_right h]; exact r_of_w_different (by simp)
  have g1 : ∀ rn, rn ∈ slotRegs → r (.GPR rn) v = r (.GPR rn) u := fun rn h => by rw [g rn, ite_eq_left h]
  have g2 : ∀ rn, rn ≠ 16#5 → rn ≠ 17#5 → r (.GPR rn) v = r (.GPR rn) u := fun rn a b => by
    by_cases h : rn ∈ slotRegs
    · exact g1 rn h
    · rw [g0 rn h, hg rn h a b]
  have key : ∀ i : Fin 11, sbpfGpr i.val ≠ 16#5 ∧ sbpfGpr i.val ≠ 17#5 := by decide
  have outside : ∀ rn : BitVec 5, ((scratchMask &&& regBit rn.toNat) == 0) = true → rn ∉ slotRegs := by
    have : ∀ f : Fin 32, ((scratchMask &&& regBit f.val) == 0) = true → BitVec.ofFin f ∉ slotRegs := by decide
    exact fun rn h => this rn.toFin h
  have hf : Arm64Frame defaultZoneMap scratchMask 0 s v := ⟨e, p, g0 _ (by decide), fun rn h => g0 rn (outside rn h), fun h => absurd h (by decide), fun a _ => congrFun m a⟩
  have hv : AtWord base (image ir plan) j v := atWord_kept L.at' p (c.trans r_of_w_same)
  have Bv : Boundary v st' n' := ⟨e, (g2 _ (by decide) (by decide)).trans hb.2.1, fun i => (g2 _ (key i).1 (key i).2).trans (hb.2.2 i)⟩
  refine (L.quiet (st' := st') ⟨hf, h1, h2, h3⟩ Bv hv hz hc).low hb.1 ha (fun rn hr => (g2 rn ?_ ?_).symm) fun a _ _ => by rw [m, hm]
  · rintro rfl; exact hr (by decide)
  · rintro rfl; exact hr (by decide)

end

#trjitt_verify_axioms Live.moved

end Trjitt.Backend.Arm64ProgramSim
