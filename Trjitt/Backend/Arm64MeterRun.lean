/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.Arm64MeterSim
import Trjitt.Backend.Arm64HostOracle
import Trjitt.Backend.X64DeadRun

/-! Delayed exhaustion on the hosted ARM64 machine. The remaining
    obligation of a block body is local. Supply a path to the exhaustion
    epilogue or to a successor, including the return stack transition.
    The checker bounds the entire run even when a test lets a debt pass. -/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64MeterRun

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.LnsymSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Arm64HostOracle Arm64ProofBase Arm64MemCallProofs TargetCfgSim Arm64Meter Arm64MeterSim
open X64Emit.Meter X64MeterCheck
open X64HostOracle (HostSide)

/-- Header execution in the linked image. The word counts include the
    out-of-line B26 on failure. -/
def Executes (ir : PackedIrProg) (p : MachPlan) (code : ByteArray) (labels : Nat → Nat) (ooc : Nat) : Prop :=
  ∀ a, a < p.blocks.size →
    let m := (plan ir p)[a]!
    ∀ (base : BitVec 64) (s : ArmState) (st : PackedIrState) (β : Int),
      let cu := st.vm.cu.toInt - β;
      -(2^62 : Int) ≤ cu → cu < 2^63 →
      Skew s st (β - m.phi) → AtWord base code (labels a) s →
        ∃ t, Arm64MeterSim.Frame s t ∧
          if m.test = true ∧ cu < m.paid ∧ cu < (scanOf ir (headers p)[a]!).2 then
            StepN arm64HostMachine (debitWords (trim m) + (loadWords (cut (trimmed m)) + 2) + 1) s t ∧
            AtWord base code ooc t ∧ Skew t st (β + min m.paid (m.sure : Int))
          else
            StepN arm64HostMachine (liveWords m) s t ∧
            AtWord base code (labels a + liveWords m) t ∧ Skew t st (β + m.paid)

section
variable {ir : PackedIrProg} {p : MachPlan} {code : ByteArray} {labels : Nat → Nat} {ooc : Nat}
  {env : HostEnv} {sys : SyscallHandler} {base : BitVec 64}
  {H : HostCallContract ir.version env sys}

/-- A state at a block label. The guest used in a local body proof may
    be better funded by β units. -/
structure Front (ir : PackedIrProg) (p : MachPlan) (base : BitVec 64) (code : ByteArray)
    (labels : Nat → Nat) (a : Nat) (cu : Int) (rs : List At) (m : HostedState) : Prop where
  idx : a < p.blocks.size
  depth : rs.length < 2^31
  here : AtWord base code (labels a) m.1
  guest : ∃ (st : PackedIrState) (β : Int), st.vm.cu.toInt - β = cu ∧ Skew m.1 st (β - (plan ir p)[a]!.phi)

/-- The epilogue was reached without changing the callback side. -/
def Exhausted (H : HostCallContract ir.version env sys) (base : BitVec 64) (code : ByteArray)
    (ooc : Nat) (s : HostedState) : Prop :=
  ∃ n t, 1 ≤ n ∧ StepN (oracleMachine H) n s (t, s.2) ∧ AtWord base code ooc t

theorem Exhausted.before {s t : HostedState} {n : Nat} (h : Exhausted (ir := ir) H base code ooc t)
    (run : StepN (oracleMachine H) n s t) (same : t.2 = s.2) :
    Exhausted (ir := ir) H base code ooc s := by
  obtain ⟨k, u, hk, r, pos⟩ := h
  rw [same] at r
  exact ⟨n+k, u, by omega, run.trans r, pos⟩

/-- A block passed by the meter must either take the exhaustion exit
    itself, or account for its path to another label. Zero-word headers
    need no special progress assumption. -/
def Body (ir : PackedIrProg) (p : MachPlan) (H : HostCallContract ir.version env sys)
    (base : BitVec 64) (code : ByteArray) (labels : Nat → Nat) (ooc : Nat)
    (S : Nat → Int → List At → HostedState → Prop) : Prop :=
  ∀ {i cu rs s}, S i cu rs s →
    let m := (plan ir p)[i]!;
    -2^62 + 2^28 < cu → cu < 0 →
    ¬(m.test = true ∧ cu < m.paid ∧ cu < (scanOf ir (headers p)[i]!).2) →
    ∀ (st : PackedIrState) (β : Int), st.vm.cu.toInt - β = cu → Skew s.1 st (β - m.phi) →
    ∀ t, StepN arm64HostMachine (liveWords m) s.1 t → Arm64MeterSim.Frame s.1 t →
      AtWord base code (labels i + liveWords m) t → Skew t st (β + m.paid) →
      Exhausted (ir := ir) H base code ooc (t, s.2) ∨
        ∃ j u rs' k t', StepN (oracleMachine H) k (t,s.2) (t',s.2) ∧
          S j (cu - (u : Nat)) rs' (t',s.2) ∧ 1 ≤ u ∧ u ≤ 2^28 ∧ Way (headers p) (plan ir p) i rs j rs' u

theorem delayed (hp : Positive p) (exec : Executes ir p code labels ooc)
    {S : Nat → Int → List At → HostedState → Prop}
    (front : ∀ {i cu rs s}, S i cu rs s → Front ir p base code labels i cu rs s)
    (body : Body ir p H base code labels ooc S)
    {a cu rs s} (start : S a cu rs s) (neg : cu < 0) (lo : -2^30 ≤ cu) :
    Exhausted (ir := ir) H base code ooc s := by
  refine dead_back (S := S) (adequate ir p hp) ?_ ?_ ?_ start neg lo
  · intro i v r x h
    exact ⟨by simpa [headers] using (front h).idx, (front h).depth⟩
  · intro i v r x h bound ht under sure
    have f := front h
    obtain ⟨st, β, eq, sk⟩ := f.guest
    have ok := block_ok ir hp f.idx
    have hb := ok.charge_bound
    have hφ := ok.phi_bound
    have cost := (headers p)[i]!.blockMaxCu.toNat_lt
    unfold reach at hb hφ
    unfold At.paid at under
    obtain ⟨t, _, run⟩ := exec i f.idx base x.1 st β (by omega) (by omega) sk f.here
    rw [eq, ← ok.sure_eq, ite_eq_left (And.intro ht (And.intro (by unfold At.paid; omega) sure))] at run
    exact ⟨_, t, Nat.succ_pos _, stepN_oracle H x.2 run.1, run.2.1⟩
  · intro i v r x h bound neg
    have f := front h
    obtain ⟨st, β, eq, sk⟩ := f.guest
    obtain ⟨t, fr, run⟩ := exec i f.idx base x.1 st β (by omega) (by omega) sk f.here
    rw [eq] at run
    split at run
    · exact .inl ⟨_, t, Nat.succ_pos _, stepN_oracle H x.2 run.1, run.2.1⟩
    · rename_i pass
      have r0 := stepN_oracle H x.2 run.1
      rcases body h bound neg pass st β eq sk t run.1 fr run.2.1 run.2.2 with stop | ⟨j,u,r',k,t',r1,h1,rest⟩
      · exact .inl (stop.before r0 rfl)
      · exact .inr ⟨j,u,r',(t',x.2),h1,fun h2 => h2.before (r0.trans r1) rfl,rest⟩

end

#trjitt_verify_axioms Exhausted.before
#trjitt_verify_axioms delayed

end Trjitt.Backend.Arm64MeterRun
