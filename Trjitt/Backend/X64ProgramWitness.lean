import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.X64Ways
import Trjitt.Backend.X64DriverInstance
import Trjitt.Backend.TargetAdequacy
import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64OracleHost
import Trjitt.Ir.TargetIrWfPasses

/-!
# Compiled programs on an existing host

For a covered program with a small image and the stated stack configuration,
`checked_run` gives `Runs` from `Begins` and a guest halt. It uses `registerHost`
with a well-formed register-only syscall handler.

* `small_run`: the program of `X64DriverInstance`, `mov64 r0, 7; add64 r0, r1; ja +1; exit; exit`. Nothing is
  assumed.
* `witness_run`: a function call, a store and a load in the callee's frame, a syscall and `exit`:

      0: mov64 r1, 21     2: mov64 r1, r0     5: stxdw [r10-8], r1
      1: call 5           3: syscall 0xabcd   6: ldxdw r0, [r10-8]
                          4: exit             7: exit

  Its two hypotheses say that the image is small. The emitter keys its shared stubs and cold words by a hash
  map, whose index is a machine word of unknown width, so the kernel cannot compute the size.

`UnitsOk` requires `0 ≤ vm.cu.toInt < 2^62`. `X64TxRunUniversal` has the statements about every verified program.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64CoverCheck

/-! ## Any checked program -/

/-- The stack `canonicalStackGuestMem` gives a program: 64 frames of 4 KiB, laid out one after the other unless the
    program moves the frame pointer itself. -/
abbrev StackFacts (ir : PackedIrProg) : Prop :=
  ir.cfg.maxCallDepth = 64 ∧ ir.cfg.stackFrameSize = 4096 ∧ (callFrameBump ir.version ir.cfg).toNat ≤ 4096 ∧ maxFrameIdx ir.cfg = 63

/-- The default configuration has them, in every version. -/
theorem stackFacts_forVersion {ir : PackedIrProg} {ver : Version} (e1 : ir.cfg = .forVersion ver) (e2 : ir.version = ver) : StackFacts ir := by
  unfold StackFacts
  rw [e1, e2]
  exact ⟨rfl, rfl, by cases ver <;> decide, rfl⟩

/-- The start states: a zeroed stack of the configured size, `r10` on top of the first frame. -/
structure Begins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)
  r10   : vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64
  units : UnitsOk vm

/-- A native return matches the meter. Status is exact except that a syscall abort
    may have any nonzero status. The PC is compared outside exhaustion and r0 only
    on success. A model fuel cutoff with positive guest units requires no return. -/
def Runs (arch : X64Arch) (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : RegisterSyscalls sys)
    (vm : VmState) (code : ExitCode) (vmF : VmState) (pos : Nat) : Prop :=
  (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
    StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys)) k
      ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 vm, pos), .of vm) m' ∧
    Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- When exhaustion implies a depleted guest meter, the fuel-cutoff
    alternative is impossible and the compiled image must return. -/
theorem Runs.return_of_depleted {arch : X64Arch} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {hsys : RegisterSyscalls sys} {vm vmF : VmState} {code : ExitCode} {pos : Nat}
    (run : Runs arch ir plan hsys vm code vmF pos) (depleted : code = .outOfCompute → vmF.cu ≤ 0) :
    ∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 vm, pos), .of vm) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1 :=
  Or.resolve_right run (fun cutoff => cutoff.2 (depleted cutoff.1))

/-- Under coverage, size, stack and entry hypotheses, the register-only host gives
    `Runs` with the observation conditions above. -/
theorem checked_run {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (hC : X64ProgramSim.Covered ir plan fast)
    (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096) (F : StackFacts ir)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : Begins ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    Runs arch ir plan hsys vm code vmF pos := by
  obtain ⟨he, hm, hr10, hu⟩ := S
  obtain ⟨f2, f3, f4, f5⟩ := F
  have hA := callAbi_call (prof := arch.profile) (cfg := ir.cfg) (by rw [f2]; decide) (by rw [f2, f3]; decide) hm hsize
  have X : Setting arch (callAbi ir.cfg.maxCallDepth) ir plan fast
      (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys) :=
    ⟨hC, registerHost_serves _ _ _ hsys, hwf, hA.wf, hA.room, hA.pre.env.imgFits, (fun h => nomatch h), hwf.units⟩
  have h10 : (vm.getReg 10).toNat = 0x200001000 := by rw [hr10, f3]; decide
  have hsz : vm.mem.stack.data.size = 262144 := by rw [hm, canonicalStackGuestMem_stack_size, f2, f3]
  exact program_whole_run X (ways X) fuel (m := ((_, pos), .of vm)) he hu
    (fun _ => ⟨by rw [hm]; rfl, by rw [hsz]; decide, by
      have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
      constructor <;> rw [eb] <;> first
        | (rw [h10, f3]; decide)
        | (rw [h10, f5, hsz]; omega)
        | (rw [hsz]; decide)⟩) rfl hA hrun

/-- A lifted program keeps its frame accesses in the frame, unless its version moves the frame pointer by hand. -/
theorem lifted_frameSafe {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (wf : TargetIrWf (liftVerifiedProgramWithRaw prog text))
    (hv : ver.manualStackFrameBump = false) : Trjitt.Ir.FrameSafe (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨h1, h2, h3, hraw⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).version = prog.version := rfl
  have e2 : (liftVerifiedProgramWithRaw prog text).numSlots = prog.numSlots := rfl
  exact {
    fixed := by rw [e1, h1]; exact hv
    operands := wf.operands
    frameOps := wf.frames
    raw := fun _ q insn hq hd => by
      rw [e1, h1, e2, h3]
      rw [e1, h1] at hd
      exact hraw q insn (by rw [← h3, ← e2]; exact hq) hd }

/-! ## A small program, nothing assumed -/

namespace Small

open Trjitt.Backend.X64DriverTotal.Covered (ir plan cfg fits verified shape front)

theorem wf : TargetIrWf ir :=
  Trjitt.Ir.OptPreset.full_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v3) _
    verified (by decide +kernel)) (fresh_lifted _ _)

theorem canon : CanonicalPlanWf packedSemantics ir plan := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt

theorem covered : X64ProgramSim.Covered ir plan (X64Safe.fastOf ir) :=
  X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt).laid (by decide +kernel) fits

theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := shape
  obtain ⟨a, b, c, d, e, f, g⟩ := front
  have h := (size_of_small ir plan h1 h2 a b c d e f g).1
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

theorem small_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs arch ir plan hsys vm code vmF pos :=
  checked_run covered image_small (by decide +kernel) arch hsys hwf fuel S pos hrun

end Small

/-! ## Calls, memory and a syscall -/

def text : ByteArray := ByteArray.mk #[
  0xb7, 0x01, 0x00, 0x00, 0x15, 0x00, 0x00, 0x00,
  0x85, 0x10, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
  0xbf, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x85, 0x00, 0x00, 0x00, 0xcd, 0xab, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x1a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
  0x79, 0xa0, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- Four blocks; the call, the accesses and the syscall are where the comment says. -/
theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc)) = #[(0, 2), (2, 4), (4, 5), (5, 8)] ∧
    ir.getSlot 1 = .callImm 5 ∧ ir.getSlot 3 = .callSyscall 0xabcd ∧ ir.getSlot 5 = .stx .b8 10 1 (-8) ∧
    ir.getSlot 6 = .ldx .b8 0 10 (-8) ∧ plan.hasInternalCalls = true ∧ plan.hasSyscalls = true := by decide +kernel

theorem wf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem canon : CanonicalPlanWf packedSemantics ir plan := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt

theorem facts : ir.version = .v0 ∧ StackFacts ir := ⟨by decide +kernel, by decide +kernel⟩

theorem frameSafe : Trjitt.Ir.FrameSafe ir := lifted_frameSafe verified wf rfl

/-- **The program is covered**, blocks the guest cannot pay for included. -/
theorem covered (fits : DriverFits ir plan) :
    X64ProgramSim.Covered ir plan (X64Safe.fastOf ir) :=
  X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt).laid (by decide +kernel) fits

/-- **Calls, memory, a syscall and `exit`, compiled and run.** -/
theorem witness_run (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs arch ir plan hsys vm code vmF pos :=
  checked_run (covered (.of_code hcode hids)) (by omega) facts.2 arch hsys hwf fuel S pos hrun

/-! ## A handler -/

/-- A syscall that costs 100 units. -/
def charge : SyscallHandler := fun _ vm => if vm.cu.toInt < 100 then .halt .outOfCompute { vm with cu := 0 } else .cont { vm with cu := vm.cu - 100 }

theorem charge_register : RegisterSyscalls charge where
  quiet := fun _ vm => by unfold charge; split <;> rename_i h <;> split at h <;> cases h <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨by decide, rfl⟩
  visible := fun _ _ _ h hc => by unfold charge; rw [hc]; split; · exact ⟨rfl, h, rfl⟩
                                  · exact ⟨h, rfl⟩

theorem charge_goes {hash : UInt32} {vm vm' : VmState} (h : charge hash vm = .cont vm') : 100 ≤ vm.cu.toInt ∧ vm' = { vm with cu := vm.cu - 100 } := by
  unfold charge at h
  split at h <;> cases h
  exact ⟨by omega, rfl⟩

theorem charge_wf : TargetSyscallWf charge where
  pcWf := by
    intro hash vm vm' hr h
    obtain ⟨-, rfl⟩ := charge_goes h
    exact ⟨hr, rfl, rfl⟩
  fp := fun h => by obtain ⟨-, rfl⟩ := charge_goes h; rfl
  haltFp := fun _ h => by unfold charge at h; split at h <;> cases h; rfl
  rodata := fun _ h => by obtain ⟨-, rfl⟩ := charge_goes h; rfl
  stack := fun h => by obtain ⟨-, rfl⟩ := charge_goes h; exact ⟨rfl, rfl, rfl⟩
  units := fun {hash st st'} h hu => by
    obtain ⟨h1, rfl⟩ := charge_goes h
    have e : (st.cu - 100).toInt = st.cu.toInt - 100 := by
      rw [Int64.toInt_sub, show (100 : Int64).toInt = 100 from rfl]
      have := hu.2
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact ⟨by show 0 ≤ (st.cu - 100).toInt; omega, by show (st.cu - 100).toInt < 2 ^ 62; have := hu.2; omega⟩

/-- `witness_run` with that handler. -/
theorem charged_run (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir charge fuel vm = .halt code vmF) : Runs arch ir plan charge_register vm code vmF pos :=
  witness_run hcode hids arch charge_register charge_wf fuel S pos hrun

#trjitt_verify_axioms Runs.return_of_depleted
#trjitt_verify_axioms checked_run
#trjitt_verify_axioms Small.small_run
#trjitt_verify_axioms charged_run
#trjitt_verify_axioms covered
#trjitt_verify_axioms witness_run

end Trjitt.Backend.X64ProgramWitness
