-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeCharge
import Trjitt.Backend.X64Inst
import Trjitt.Backend.Arm64Inst

/-!
# Native debits inside the compiled images

At an x86 door the signed potential belongs to the checked table that the
driver actually read. ARM64 currently debits the whole block and branches
to a replay stub on a short budget. Its difference from the checked plan is
exactly the outgoing potential. In particular it vanishes on transfers.
-/

set_option autoImplicit false
namespace Trjitt.Backend.NativeCharge

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open Trjitt.Tactics.FrameSpec TargetCfgSim

variable {ir : PackedIrProg} {sys : SyscallHandler} {p : MachPlan}
  {vm : VmState} {st : PackedIrState} {k i : Nat}

namespace X86

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.MemAndCallSim
open MachPlanSliceProofs
open X64Emit X64IsaLemmas X64SliceSim X64BlockRun X64DriverWalk X64DriverTotal
open X64ProgramSim X64Adequacy X64Rel X64MemBetween X64ReturnSites X64OpSimCall
open X64HostOracle (HostSide HostCallContract)
open X64WholeSim X64EntryLive X64LayoutProofs X64CallKit X64BranchSites X64CodeBuf

variable {arch : X64Arch} {a : X64Abi} {fast : Bool}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
  {vmE : VmState} {m : X64Arch.MachineState × HostSide}

abbrev balance (s : State) := (s.cpu.gpr.get x64Cu).toInt

theorem image (s : X64AdequacyBundle.Site) :
    X64Safe.target.compile s ir p = compileX64 ir p := by
  change X64Safe.compileIn #[] ir p = _
  unfold X64Safe.compileIn
  rfl

/-- Match each emitted head to the fast prefix ending at this packed state.
Even a failing test has executed its debit. Its signed intermediate result
is retained, and execution of the shared exit reports zero. -/
theorem header (X : Setting arch a ir p fast H) (hi : i < p.blocks.size)
    (prefixRun : iter (packedColdStep ir sys) k (.running { vm := vm }) = some (.running st))
    (units : 0 ≤ st.vm.cu.toInt ∧ st.vm.cu.toInt < 2 ^ 62)
    (G : Guest ir p fast sys vm vmE st m.2)
    (door : LiveIn arch a ir p vmE (doorAt ir p i) st (-(meterAt ir p i).phi) m.1.1) :
    let b := meterAt ir p i
    let next := if Fails ir p i st.vm.cu.toInt then finalAt ir p (ir.numSlots + 5)
                else offAt ir p (headSt ir p i)
    ∃ n t, StepN (arch.oracleMachine H) n m t ∧
      X64At arch.profile.feat a.codeBase (X64Safe.target.compile ⟨arch, a⟩ ir p).code next t.1.1 ∧
      LiveIn arch a ir p vmE next st b.paid t.1.1 ∧
      balance m.1.1 - balance t.1.1 = b.charge ∧
      balance t.1.1 = st.vm.cu.toInt - b.paid ∧
      Accounts ir p.blocks (checkedMeter ir p.blocks (drvHasPro ir (drvInp p))) sys vm k
        (.running st) (balance t.1.1) (-b.paid) ∧
      (observes (Meter.scanOf ir (drvInp p).headers[i]!).1 →
        balance t.1.1 = st.vm.cu.toInt - p.blocks[i]!.blockMaxCu.toNat) ∧
      (Fails ir p i st.vm.cu.toInt → ∃ j u, StepN (arch.oracleMachine H) j t u ∧
        HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } u.1.1) := by
  dsimp only
  have hi' : i < (drvInp p).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨e, h1, h2, -⟩ := X.layout hi
  have wt : Walk (fixedIds ir (drvInp p)) e (hot ir (drvInp p) (i + 1)).1 := by
    rw [h2]; unfold blockFinish blockTail; infer_instance
  have small := X.small hi
  obtain ⟨n, t, r, -, C⟩ := head_run (a := arch) (fast := fast) (F := ir.cfg.stackFrameSize)
    (β := 0) (ms := m.1) X.cov.fits X.starts hi' small ((h1.walk inferInstance).trans wt)
    (st := st) ⟨by omega, by omega⟩
    ⟨by rw [Int.add_zero]; exact door.1, door.2.1, door.2.2, fun h => G.framePos X door h⟩
  rw [Int.sub_zero, Int.add_zero] at C
  have hp := small.phi
  have hc := small.charge
  have paid : (meterAt ir p i).paid = (meterAt ir p i).charge - (meterAt ir p i).phi := rfl
  have before : balance m.1.1 = st.vm.cu.toInt + (meterAt ir p i).phi :=
    X64MeterSim.boundary_toInt_exact door.1 (by omega) (by omega) (by omega)
  have after : balance t.1 = st.vm.cu.toInt - (meterAt ir p i).paid :=
    X64MeterSim.boundary_toInt_exact C.rel rfl (by omega) (by omega)
  have pos : ∀ j, j < p.blocks.size → 0 < p.blocks[j]!.blockMaxCu.toNat := by
    intro j hj
    have h := (X.meter.block j (by rw [ofPlan_headers_size]; exact hj)).cost_pos
    rw [ofPlan_header _ _ hj] at h
    exact h
  have ok := checkedMeter_sound ir p.blocks (drvHasPro ir (drvInp p)) pos
  refine ⟨n, (t, m.2), X64Arch.stepN_oracle_of_machine arch H m.2 r, ?_,
    ⟨C.rel, C.at_, C.inv.mem⟩, ?_, after, accounts ok prefixRun ?_, ?_, ?_⟩
  · rw [image]; exact C.at_
  · change balance m.1.1 - balance t.1 = _
    omega
  · exact after.trans Int.sub_eq_add_neg
  · intro obs
    have h := transfer (X.meter.block i hi') obs
    rw [ofPlan_header _ _ hi] at h
    exact after.trans (congrArg (st.vm.cu.toInt - ·) h)
  · intro fail
    rw [ite_eq_left fail] at C
    obtain ⟨j, u, q, h⟩ := of_execReach arch (spent_run X (vmE := vmE) (st := st)
      (s := t.1) (d := (meterAt ir p i).paid) ⟨C.rel, C.at_, C.inv.mem⟩) t.2
    exact ⟨j, (u, m.2), X64Arch.stepN_oracle_of_machine arch H m.2 q, h⟩


/-- At the actual last slot, the remaining debit is exactly the cost
of the transfer itself. The same register is the syscall input. -/
theorem hand (X : Setting arch a ir p fast H) (hi : i < p.blocks.size)
    {cu : Nat} {e : EmitState} {s : State}
    (h : HandAt ir p i cu e st)
    (live : LiveIn arch a ir p vmE (offAt ir p e) st 1 s)
    (prefixRun : iter (packedColdStep ir sys) k (.running { vm := vm }) = some (.running st)) :
    balance s = st.vm.cu.toInt - ((meterAt ir p i).paid - cu) ∧
    balance s = st.vm.cu.toInt - 1 ∧
    Accounts ir p.blocks (checkedMeter ir p.blocks (drvHasPro ir (drvInp p))) sys vm k
      (.running st) (balance s) (-1) ∧
    ∀ hash, ir.getSlot st.vm.pc = .callSyscall hash →
      stepSyscallYield? ir st = some (hash, syscallVm st) ∧
      balance s = (syscallVm st).cu.toInt := by
  have f := h.funds
  have ub : st.vm.cu.toInt < 2^63 := st.vm.cu.toBitVec.toInt_lt
  have read : balance s = st.vm.cu.toInt - 1 :=
    X64MeterSim.boundary_toInt_exact live.1 rfl (by omega) (by omega)
  have pos : ∀ j, j < p.blocks.size → 0 < p.blocks[j]!.blockMaxCu.toNat := by
    intro j hj
    have a := (X.meter.block j (by rw [ofPlan_headers_size]; exact hj)).cost_pos
    rw [ofPlan_header _ _ hj] at a
    exact a
  have ok := checkedMeter_sound ir p.blocks (drvHasPro ir (drvInp p)) pos
  have laid := h.laid X hi
  refine ⟨by rw [h.paid]; omega, read, accounts ok prefixRun (by change _ = st.vm.cu.toInt + _; omega),
    fun hash op => ⟨?_, read.trans laid.pred.symm⟩⟩
  simp [stepSyscallYield?, laid.hcu, Nat.not_le.mpr laid.hlt, h.cold, op, syscallVm]

#trjitt_verify_axioms header
#trjitt_verify_axioms hand

end X86

namespace A64

open BitVec Trjitt.Tactics.LnsymSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Arm64ProgramSim Arm64Driver Arm64Emit Arm64MemCallProofs Arm64ProofBase
open Arm64IsaLemmas (xCu)
open Arm64HostOracle Arm64Relocation

variable {env : HostEnv} {base sp ra fb : BitVec 64} {s : ArmState}
  {H : HostCallContract ir.version env sys}

abbrev balance (u : ArmState) := (r (.GPR xCu) u).toInt

theorem read {d : Nat} (b : Boundary s st d) (h : 0 ≤ st.vm.cu.toInt) (small : d < 2^32) :
    balance s = st.vm.cu.toInt - d := by
  have skew : Arm64MeterSim.Skew s st (d : Int) := by
    unfold Arm64MeterSim.Skew
    rw [BitVec.ofInt_natCast]
    exact b
  have ub : st.vm.cu.toInt < 2^63 := st.vm.cu.toBitVec.toInt_lt
  exact skew.exact (by omega) (by omega)

theorem image (q : Arm64AdequacyBundle.Arm64Site) :
    (Arm64Safe.target.compile q ir p).code = Arm64Driver.image ir p := by
  change (compileArm64 ir p).code = _
  exact Arm64ProgramWitness.compiled_image

/-- Execute the production header, including the short-budget branch.
The checked plan and this header agree up to the local residual, with
no difference at a transfer. -/
theorem header (q : Arm64AdequacyBundle.Arm64Site)
    (X : Setting ir p H base fb) (hp : Arm64Meter.Positive p)
    (a : AtBlock ir p env base sp ra fb i st s)
    (prefixRun : iter (packedColdStep ir sys) k (.running { vm := vm }) = some (.running st))
    (units : 0 ≤ st.vm.cu.toInt) :
    let b := (Arm64Meter.plan ir p)[i]!
    let cost := p.blocks[i]!.blockMaxCu.toNat
    let t := (pickAt ir p i).2
    let next := if st.vm.cu.toInt < cost then oocWord ir p t else word (blockHead p i t)
    ∃ n u, StepN arm64HostMachine n s u ∧
      AtWord base (Arm64Safe.target.compile q ir p).code next u ∧
      Live ir p env base sp ra fb st cost next u ∧
      balance s - balance u = cost ∧
      balance u + (b.phi - b.charge + cost) = st.vm.cu.toInt - b.paid ∧
      Accounts ir p.blocks (checkedMeter ir p.blocks (Arm64Meter.callee ir)) sys vm k
        (.running st) (balance u) (-(cost : Int)) ∧
      (observes (X64Emit.Meter.scanOf ir (Arm64Meter.headers p)[i]!).1 →
        balance u = st.vm.cu.toInt - b.paid) := by
  dsimp only
  have B := Arm64ProgramSim.Fits.pick X.cov.fits a.lt
  obtain ⟨n, u, run, L⟩ := Arm64ProgramSim.header X a.lt B a.live
  have before := read a.live.rel units (by decide)
  have after := read L.rel units p.blocks[i]!.blockMaxCu.toNat_lt
  have ok := checkedMeter_sound ir p.blocks (Arm64Meter.callee ir) hp
  refine ⟨n, u, run, ?_, L, by omega, ?_, accounts ok prefixRun ?_, ?_⟩
  · rw [image]; exact L.at'
  · unfold X64Emit.Meter.At.paid
    omega
  · exact after.trans Int.sub_eq_add_neg
  · intro obs
    have e := transfer (Arm64Meter.block_ok ir hp a.lt) obs
    rw [Arm64Meter.header_eq a.lt] at e
    exact after.trans (congrArg (st.vm.cu.toInt - ·) e.symm)

/-- The production slot invariant gives the register at every paid
transfer, including a returning exit and both forms of internal call. -/
theorem hand (X : Setting ir p H base fb) (hp : Arm64Meter.Positive p)
    {isl : Arm64Island} {si n : Nat} {t : HotSt} {u : SlotSt}
    (a : At ir p env base sp ra fb isl i t si u st s n)
    (term : (ir.getSlot u.pc).isBlockTerminator = true)
    (one : (ir.getSlot u.pc).maxCu = 1)
    (prefixRun : iter (packedColdStep ir sys) k (.running { vm := vm }) = some (.running st)) :
    balance s = st.vm.cu.toInt - 1 ∧
    Accounts ir p.blocks (checkedMeter ir p.blocks (Arm64Meter.callee ir)) sys vm k
      (.running st) (balance s) (-1) ∧
    ∀ hash, ir.getSlot st.vm.pc = .callSyscall hash →
      stepSyscallYield? ir st = some (hash, X64OpSimCall.syscallVm st) ∧
      balance s = (X64OpSimCall.syscallVm st).cu.toInt := by
  have endCost := (a.last X term).2
  have h := a.live.rel
  have f := a.fund
  rw [endCost, one, Nat.zero_add] at h f
  have pos : 1 ≤ st.vm.cu.toInt := f
  have eq : balance s = st.vm.cu.toInt - 1 := read h (by omega) (by decide)
  have ok := checkedMeter_sound ir p.blocks (Arm64Meter.callee ir) hp
  refine ⟨eq, accounts ok prefixRun (by change _ = st.vm.cu.toInt + _; omega),
    fun hash op => ⟨?_, eq.trans (Arm64SliceSim.cu_pred_toInt (cu := st.vm.cu) (by omega)).symm⟩⟩
  simp [stepSyscallYield?, a.funded (by omega), Nat.not_le.mpr (a.num X), a.live.cold, op, X64OpSimCall.syscallVm]

#trjitt_verify_axioms header
#trjitt_verify_axioms hand

end A64
end Trjitt.Backend.NativeCharge
