import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.X64RoundTrip
import Trjitt.Backend.SlotSimSpec
import Trjitt.Backend.TargetAdequacy
import Trjitt.Ir.OperandWfPasses

/-! # From reference sBPF execution to the x86-64 image under ZellicX86

A slot simulation of the optimized IR by the compiled image, whose halt
relation is the ABI halt relation, carries every reference run that is not cut
short by fuel to a native return with the same observations.

The simulation's halt relation only has to deliver what the caller reads:
exact meter, exact status except for a nonzero syscall abort, halt PC outside
exhaustion, and `r0` on success. Registers after a failed run
are not part of it, so a stub that reports out-of-compute without running the
funded prefix of a pure block still fits. -/

namespace Trjitt.Backend.X64WholeSim

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.SlotSimSpec
open Trjitt.Backend.X64Emit Trjitt.Backend.X64Adequacy
open Trjitt.EndToEnd

/-- What the C caller reads after the native code returns, against a guest result.
    The meter is exact. A syscall abort permits any nonzero status and requires
    the guest PC. Exhaustion requires status 1 and permits any PC. All other
    exits require both exact fields. Only success constrains r0. -/
structure Observed (abi : X64Abi) (code : ExitCode) (vm : VmState) (s : ZellicX86.State) : Prop where
  clean  : atCleanReturn abi s
  exit   : code ≠ .syscallAbort → readExitCode abi s = code.toUInt32
  abort  : code = .syscallAbort → readExitCode abi s ≠ 0
  cu     : readRemCu abi s = vm.cu
  haltPc : code ≠ .outOfCompute → readHaltPc abi s = vm.pc.toUInt64
  r0     : code = .ok → readRetR0 abi s = vm.getReg 0

/-- The generic report characterizes all the x86-64 observation fields. -/
theorem observed_iff {a : X64Abi} {code : ExitCode} {vm : VmState} {s : State} :
    Observed a code vm s ↔ atCleanReturn a s ∧
      HaltReport code vm (readExitCode a s) (readRemCu a s) (readHaltPc a s) (readRetR0 a s) := by
  rw [haltReport_iff]
  exact ⟨fun h => ⟨h.clean, h.exit, h.abort, h.cu, h.haltPc, h.r0⟩,
    fun ⟨c, e, a, u, p, r⟩ => ⟨c, e, a, u, p, r⟩⟩

namespace ReturnExample
open X64Machine

def abi : X64Abi :=
  { codeBase := x64CodeBase, codeLen := 4096, ctx := x64CtxBase, stackBase := 0x300000,
    stackDepth := 4088, retAddr := x64RetAddr, saved := ⟨0, 0, 0, 0, 0, 0⟩,
    rodataPtr := 0, stackPtr := x64MemBase, heapPtr := 0, inputPtr := 0,
    syscallTramp := 0, userData := 0 }

def returned (status : UInt8) : State :=
  let s := loadImage ByteArray.empty ⟨(Array.replicate 96 0).push status⟩ ByteArray.empty
  { s with cpu := { s.cpu with rip := x64RetAddr, gpr := { s.cpu.gpr with rsp := 0x301000 } } }

def guest (pc : Nat) : VmState := { (default : VmState) with pc, cu := 0 }

set_option maxRecDepth 8192 in
/-- Actual context reads allow a stale zero PC on exhaustion and a noncanonical
    abort status. Swapping the two exceptions would admit neither example. -/
theorem observed_examples :
    Observed abi .outOfCompute (guest 17) (returned 1) ∧
    readHaltPc abi (returned 1) ≠ (guest 17).pc.toUInt64 ∧
    Observed abi .syscallAbort (guest 0) (returned 9) ∧
    readExitCode abi (returned 9) ≠ ExitCode.syscallAbort.toUInt32 ∧
    ¬ Observed abi .syscallAbort (guest 17) (returned 9) ∧
    ¬ Observed abi .outOfCompute (guest 0) (returned 9) := by
  have clean (c : UInt8) : atCleanReturn abi (returned c) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have status : readExitCode abi (returned 9) = 9 := rfl
  have pc : readHaltPc abi (returned 9) = 0 := rfl
  refine ⟨⟨clean _, fun _ => rfl, (fun h => nomatch h), rfl, fun h => absurd rfl h, fun h => nomatch h⟩,
    ?_, ⟨clean _, fun h => absurd rfl h, fun _ => ?_, rfl, fun _ => rfl, fun h => nomatch h⟩,
    ?_, fun h => ?_, fun h => ?_⟩
  · change (0 : UInt64) ≠ 17
    decide
  · rw [status]; decide
  · rw [status]; decide
  · exact absurd (pc.symm.trans (h.haltPc (by decide))) (by decide)
  · exact absurd (status.symm.trans (h.exit (by decide))) (by decide)

#trjitt_verify_axioms observed_examples
end ReturnExample

theorem Observed.of_haltRel {abi : X64Abi} {code : ExitCode} {vm : VmState} {s : ZellicX86.State}
    (h : HaltRel abi code vm s) : Observed abi code vm s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := haltRel_observes abi code vm s h
  exact ⟨h1, h2, h3, h4, fun _ => h5, h6⟩

theorem Observed.of_ooc {abi : X64Abi} {vm vm' : VmState} {s : ZellicX86.State}
    (h : HaltRel abi .outOfCompute vm' s) (hcu : vm'.cu = vm.cu) :
    Observed abi .outOfCompute vm s := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := haltRel_observes abi .outOfCompute vm' s h
  exact ⟨h1, h2, h3, h4.trans hcu, fun hn => absurd rfl hn, fun he => by cases he⟩

/-- A slot simulation of `ir` by the image `compileX64 ir plan` placed by `abi`. -/
structure X64Sim (a : X64Arch) (abi : X64Abi) (ir : PackedIrProg) (plan : MachPlan)
    (sys : SyscallHandler) where
  sim    : SlotSim a.machine ir sys
  loaded : ∀ st ms, sim.rel st ms →
    CodeBuf.LoadedX64 a.profile.feat ms.1 abi.codeBase (compileX64 ir plan).code
  halts  : ∀ code vm ms, sim.stop code vm ms → Observed abi code vm ms.1

/-- A run of the IR the image was compiled from. -/
theorem X64Sim.run {a : X64Arch} {abi : X64Abi} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} (x : X64Sim a abi ir plan sys) (fuel : Nat) (vm0 : VmState)
    (ms0 : X64Arch.MachineState) {code : ExitCode} {vm : VmState}
    (entry : x.sim.rel { vm := vm0 } ms0)
    (run : packedSemantics.runFuel ir sys fuel vm0 = .halt code vm) :
    CodeBuf.LoadedX64 a.profile.feat ms0.1 abi.codeBase (compileX64 ir plan).code ∧
    ((∃ k ms', 1 ≤ k ∧ StepN a.machine k ms0 ms' ∧ Observed abi code vm ms'.1) ∨
      (code = .outOfCompute ∧ ¬ vm.cu ≤ 0)) := by
  refine ⟨x.loaded _ _ entry, ?_⟩
  rcases x.sim.run_state fuel { vm := vm0 } ms0 entry (packedIrStateValid_init vm0) run with
    ⟨k, ms', hk, steps, stop⟩ | cut
  · exact .inl ⟨k, ms', hk, steps, x.halts _ _ _ stop⟩
  · exact .inr cut

/-- Reference execution of a verified program against the image compiled from
    its optimized IR. The pass is any verified pass that keeps the slot count. -/
theorem sbpf_compileX64_e2e_sound
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram)
    (hver : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (a : X64Arch) (abi : X64Abi)
    (x : X64Sim a abi (opt.run (liftVerifiedProgramWithRaw prog text))
      (buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text))
        (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text)))) sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : X64Arch.MachineState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hentry : x.sim.rel { vm := vm0 } ms0)
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let irOpt := opt.run (liftVerifiedProgramWithRaw prog text)
    let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
    OperandWf (liftVerifiedProgramWithRaw prog text) ∧
    CanonicalPlanWf packedSemantics irOpt plan ∧
    CodeBuf.LoadedX64 a.profile.feat ms0.1 abi.codeBase (compileX64 irOpt plan).code ∧
    ((∃ k ms', 1 ≤ k ∧ StepN a.machine k ms0 ms' ∧ Observed abi code vmSbpf ms'.1) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0)) := by
  let ir0 := liftVerifiedProgramWithRaw prog text
  let irOpt := opt.run ir0
  have hwf0 : PackedIrWf ir0 := verifyProgramWithConfig_liftWithRaw_wf ver text entryPc cfg prog hver
  have hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
  have hnumOpt : irOpt.numSlots < 2 ^ 32 := by
    rw [hoptNum ir0]
    change prog.numSlots < 2 ^ 32
    rw [verifyProgramWithConfig_numSlots_eq ver text entryPc cfg prog hver]
    omega
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entryPc cfg prog hver hslots sys fuel vm0]
    exact hsbpf
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys fuel vm0 ⟨hregs, hpc0, hfr0⟩
  refine ⟨verifyProgramWithConfig_liftWithRaw_operandWf ver text entryPc cfg prog hver,
    buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt, x.loaded _ _ hentry, ?_⟩
  cases hrun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hrun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hrun] at hobs
    obtain ⟨hcode, hpc, hcu, _, _, hr0⟩ := hobs
    subst hcode
    rcases (x.run fuel vm0 ms0 hentry hrun).2 with ⟨k, ms', hk, steps, o⟩ | ⟨hc, hncu⟩
    · refine .inl ⟨k, ms', hk, steps, ⟨o.clean, o.exit, o.abort, ?_, ?_, ?_⟩⟩
      · rw [o.cu, hcu]
      · intro hne; rw [o.haltPc hne, hpc]
      · intro hok
        rw [o.r0 hok, hr0 hok]
    · exact .inr ⟨hc, by rw [← hcu]; exact hncu⟩

/-- The IR that `cabiOptPass` hands to `compileX64` is operand-well-formed. -/
theorem cabi_image_operandWf (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    OperandWf (cabiOptPass.run (liftVerifiedProgramWithRaw prog text)) :=
  FlatOptimizer.full_operandWf _ (verifyProgramWithConfig_liftWithRaw_operandWf ver text entryPc cfg prog hver)

#trjitt_verify_axioms cabi_image_operandWf
#trjitt_verify_axioms Observed.of_haltRel
#trjitt_verify_axioms Observed.of_ooc
#trjitt_verify_axioms X64Sim.run
#trjitt_verify_axioms sbpf_compileX64_e2e_sound

end Trjitt.Backend.X64WholeSim
