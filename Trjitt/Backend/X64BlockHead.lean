import Trjitt.Backend.X64BlockFunded
import Trjitt.Backend.X64MeterLook
import Trjitt.Backend.X64MeterSim

/-!
# The head of a block

`head_run` takes the host from a block's door over what the meter has there. `β` are the units the guest `st` has beyond those of the guest that
runs natively, which has `st.vm.cu.toInt - β`. If that one surely runs out in the block the host leaves for `oocPureShared`; any other goes on at
the block's first slot, also one that has nothing left where the plan has no test.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64MeterSim Trjitt.Backend.X64MeterCheck

/-- The numbers of a plan are small: constants up to `reach`, and blocks of at most `2 ^ 27` units. -/
structure MeterSmall (m : Meter.At) : Prop where
  phi    : m.phi.natAbs ≤ 2 ^ 20
  charge : m.charge.natAbs ≤ 2 ^ 27
  sure   : m.sure ≤ 2 ^ 27

/-- **From the door of a block to its first slot**, or out of the block for want of units. -/
theorem head_run {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F : Nat}
    {fast : Bool} {ir : PackedIrProg} {p : MachPlan} (h : DriverFits ir p) (hsw : StartsWf ir (drvInp p)) {i : Nat}
    (hi : i < (drvInp p).headers.size) (hm : MeterSmall (meterAt ir p i))
    (w1 : Walk (fixedIds ir (drvInp p)) (headSt ir p i) (hot ir (drvInp p) (i + 1)).1)
    {st : PackedIrState} {ms : X64Arch.MachineState} {β : Int}
    (hv : -2 ^ 62 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (C : HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code (doorAt ir p i) (-(meterAt ir p i).phi + β) st ms.1) :
    ∃ k mt, StepN a.machine k ms mt ∧ Calmly ver cfg a.profile.feat env L top st ms.1 st mt.1 ∧
      HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code
        (if (meterAt ir p i).test = true ∧ st.vm.cu.toInt - β < (meterAt ir p i).paid ∧ st.vm.cu.toInt - β < ((meterAt ir p i).sure : Int)
          then finalAt ir p (ir.numSlots + 5)
          else x64RemapOff (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2 (headSt ir p i).cb.bytes.size)
        ((meterAt ir p i).paid + β) st mt.1 := by
  have P := placed_block h hsw hi
  have w0 : Walk (fixedIds ir (drvInp p)) (blockS0 ir p i) (headSt ir p i) := inferInstance
  have ext := P.ext_at w0 w1
  have wd : Walk (fixedIds ir (drvInp p)) (doorSt ir (drvInp p) i) (headSt ir p i) := inferInstance
  have hw := (door_good h hi (wd.trans w1)).wf
  have eT : (doorSt ir (drvInp p) i).targets = drvTargets ir (drvInp p) := (walk_door ir (drvInp p) i).targets.trans P.targets
  have LO := compiled_oocPureShared h
  have eid : (doorSt ir (drvInp p) i).targets.oocPureShared.toNat = ir.numSlots + 5 := by
    rw [eT]; exact toUInt32_toNat_of_lt (by have := fixedIds_lt h; unfold fixedIds at this; omega)
  obtain ⟨m1, m2, m3⟩ := hm
  have hp : (meterAt ir p i).paid = (meterAt ir p i).charge - (meterAt ir p i).phi := rfl
  obtain ⟨k, mt, r, hrel, hat, hf, -⟩ := sim_meter_emit a env.code.base (ptid := (mkFixedTargets ir.numSlots).pcTable)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw (wf_compiled h) ext h.bytes
    (by rw [eid]; exact LO.lt) (by rw [eid]; exact LO.valid) (by rw [eid]; exact LO.inside) h.image (door_looksBack h hsw hi) C.rel C.at_
  rw [eid] at hat
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hq : Quiet a.profile.feat st ms.1 st mt.1 := ⟨hf, rfl, rfl, rfl⟩
  exact ⟨k, mt, r, ⟨rfl, Quiet.vec hq, fun _ hI => memInv_quiet hq hI⟩, hrel, hat, ⟨HL, memInv_quiet hq hM⟩, C.inv.frame⟩

#trjitt_verify_axioms head_run

end Trjitt.Backend.X64BlockRun
