import Trjitt.CAbiExportsProofs
import Trjitt.EndToEnd
import Trjitt.Backend.X64Inst
import Trjitt.Backend.X64SkewHost
import Trjitt.Backend.Arm64TargetCompile
import Trjitt.Backend.Arm64Inst

/-!
# The images the C interface returns

`registries_export` is about `trjitt_cabi_compile_code_with_registries_preset_workers`, which `trjitt_host_compile_with_registries` calls: the bytes it returns are an
image of `compileFor`. `image_x64` and `image_arm64`: a run of such an image ends with what the bytecode interpreter computes, for every text, both pipelines and
every version. There is no coverage check among the premises, and the number of threads does not matter. With `SyscallsMetered`, the
`image_x64_ends` and `image_arm64_ends` theorems also give the final memory, accounts included, and the host side on success.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports
open Trjitt.Backend.TargetCfgSim
open Trjitt.EndToEnd (mkAgaveConfig_targetWf)
open Trjitt.Backend.X64HostOracle (HostSide)

/-- The guest result `vm` with exit code `code`, as the caller reads it from the context after a return. -/
structure Reads (e : UInt32) (c : Int64) (h r : UInt64) (code : ExitCode) (vm : VmState) : Prop where
  exit   : code ≠ .syscallAbort → e = code.toUInt32
  abort  : code = .syscallAbort → e ≠ 0
  cu     : c = vm.cu
  /-- A run that ends for want of units is told no place. -/
  haltPc : code ≠ .outOfCompute → h = vm.pc.toUInt64
  r0     : code = .ok → r = vm.getReg 0

theorem Reads.of_obs {e : UInt32} {c : Int64} {h r : UInt64} {code : ExitCode} {v w : VmState} (R : Reads e c h r code v) (o : Trjitt.EndToEnd.VmExitObsEq code v w) :
    Reads e c h r code w := by
  obtain ⟨o1, o2, -, -, o3⟩ := o
  exact ⟨R.exit, R.abort, R.cu.trans o2, fun hc => by rw [← o1]; exact R.haltPc hc, fun k => (R.r0 k).trans (o3 k)⟩

/-- A text and what it verifies to. -/
structure Text where
  ver   : Version
  cfg   : AgaveConfig
  text  : ByteArray
  entry : Nat
  prog  : VerifiedProgram
  ok    : verifyProgramWithConfig ver text entry cfg = .ok prog
  hcfg  : TargetConfigWf cfg
  small : text.size / 8 < 2 ^ 23

section
variable (T : Text) (o : OptPreset)

/-- The program the backends get. -/
abbrev Text.ir : PackedIrProg := o.pass.run (liftVerifiedProgramWithRaw T.prog T.text)

theorem Text.wf : TargetIrWf (T.ir o) :=
  optPreset_targetIrWf o _ (verifyProgramWithConfig_targetIrWf _ _ _ _ T.hcfg _ T.ok T.small) (fresh_lifted T.prog T.text)

theorem Text.header : (T.ir o).version = T.ver ∧ (T.ir o).cfg = T.cfg ∧ (T.ir o).entryPc = T.prog.entryPc := by
  obtain ⟨h1, h2, -, -⟩ := verifyProgramWithConfig_raw_operandOk T.ok
  obtain ⟨⟨e1, e2, -, -⟩, e5⟩ := Arm64TargetCompile.runPreset_header (some o) (liftVerifiedProgramWithRaw T.prog T.text)
  exact ⟨e1.trans h1, e2.trans h2, e5⟩

theorem Text.canon : CanonicalPlanWf packedSemantics (T.ir o) (buildMachPlan (T.ir o) (FastFrontend.buildBlockBoundsCfg (T.ir o))) :=
  buildMachPlan_canonicalWf _ (T.wf o).toPackedIrWf (T.wf o).numSlots_lt

/-- The state a caller may start a program in. -/
structure Text.Starts (vm : VmState) : Prop where
  regs   : RegsWf vm
  pc     : vm.pc = T.prog.entryPc
  frames : vm.frames = #[]

theorem Text.entry_state {vm : VmState} (h : T.Starts vm) : EntryState (T.ir o) vm := ⟨h.regs, h.pc.trans (T.header o).2.2.symm, h.frames⟩

/-- The optimized program ends as the interpreter does. -/
theorem Text.runs {sys : SyscallHandler} (hsys : TargetSyscallWf sys) {fuel : Nat} {vm vmF : VmState} {code : ExitCode} (h : T.Starts vm)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    ∃ v, packedSemantics.runFuel (T.ir o) sys fuel vm = .halt code v ∧ Trjitt.EndToEnd.VmExitObsEq code v vmF := by
  have hs := o.pass.sound (liftVerifiedProgramWithRaw T.prog T.text) sys hsys.pcWf fuel vm ⟨h.regs, h.pc, h.frames⟩
  rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok (by have := T.small; omega) sys fuel vm, hrun] at hs
  revert hs
  cases packedSemantics.runFuel (T.ir o) sys fuel vm with
  | cont _ => exact fun h => h.elim
  | halt c v => rintro ⟨rfl, hs⟩; exact ⟨v, rfl, hs⟩

/-- It leaves the same return data, after `ok` and when the units ran out. -/
theorem Text.returns {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hq : SyscallsMetered sys) {fuel : Nat} {vm vmF v : VmState} {code : ExitCode}
    (hk : ReturnData.Asked code) (h : T.Starts vm)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) (hv : packedSemantics.runFuel (T.ir o) sys fuel vm = .halt code v) : HostSide.of v = .of vmF := by
  have e : packedSemantics.runFuel (liftVerifiedProgramWithRaw T.prog T.text) sys fuel vm = .halt code vmF :=
    (verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok (by have := T.small; omega) sys fuel vm).trans hrun
  exact HostSide.of_eq (ReturnData.same_side (fun s hs => o.pass.sound (liftVerifiedProgramWithRaw T.prog T.text) s hs fuel vm ⟨h.regs, h.pc, h.frames⟩) hsys.pcWf hq hk hv e)

end

theorem compileFor_x64 (order : Array UInt32) : compileFor 2 order = X64Safe.compileIn order := rfl
theorem compileFor_arm64 (order : Array UInt32) : compileFor 1 order = Arm64TargetCompile.compileArm64Target order := rfl

/-- The plan of a program, as both backends are given it. -/
abbrev planFor (ir : PackedIrProg) : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- **x86-64**, for any table policy `policy` (including lazy-read tables where unopened rows start at `ro_len = 0`). -/
theorem image_x64_policy_ends {policy : X64HostOracle.HostLayout → GuestMem → Prop}
    (T : Text) (o : OptPreset) {order : Array UInt32} (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys policy)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState} (hvm : T.Starts vm) (hm : X64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
        (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF ∧
      (code = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi vmF.mem m'.1.1 policy ∧ m'.2 = .of vmF) ∧
      (code = .outOfCompute → SyscallsMetered sys → m'.2 = .of vmF ∨ ∃ v,
        packedSemantics.runFuel (T.ir o) sys fuel vm = .halt .outOfCompute v ∧
        X64HostOracle.HostSide.of v = .of vmF ∧ X64Safe.CallTrace host.machine (T.ir o) sys vm m m' v)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  have A : X64Safe.SafeImage (T.ir o) (compileFor 2 order (T.ir o) (planFor (T.ir o))) policy := by
    rw [compileFor_x64] at hcode ⊢
    exact X64Safe.safeImage (policy := policy) order (T.wf o) (T.canon o) hcode
  clear hcode
  -- which image it is does not matter from here on
  generalize compileFor 2 order (T.ir o) (planFor (T.ir o)) = art at A host hm
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hrun
  obtain ⟨h1, h2, -⟩ := T.header o
  revert hm; revert host
  rw [← h1, ← h2]
  intro host hm
  rcases A.run s host hsys (A.accepts s host hsys (T.entry_state o hvm) hm) hv with ⟨k, m', hk, hs, hh, calls⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
    refine .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs, fun e hq => ?_, fun e hq => ?_⟩ <;> subst e
    rotate_left
    · have side := T.returns o hsys hq (.inr rfl) hvm hrun hv
      exact (calls rfl).imp (fun h => h.trans side) (fun trace => ⟨v, hv, side, trace⟩)
    obtain ⟨f1, f2⟩ := A.final s host hsys hh
    exact ⟨by rw [← obs.2.2.2.1]; exact f1, f2.trans (T.returns o hsys hq (.inl rfl) hvm hrun hv)⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- **x86-64 with lazy-read external account tables (`X64ServingHost.LazyReader.ReadMap C`).**
    Every compiled program executed under a lazy-read host matches sBPF guest semantics over the
    full underlying account bytes, with initially soft-closed (`ro_len = 0`) read-only or CoW rows
    opened on demand (`ReadMap C` specializes `SkewTableOk C` by leaving direct-writable rows at
    their existing mapped permissions). For arbitrary table policies including `SkewTableOk C`,
    see `image_x64_policy_ends`. -/
theorem image_x64_skew_lazy_ends (C : X64HostOracle.Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys (X64ServingHost.LazyReader.ReadMap C))
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState} (hvm : T.Starts vm) (hm : X64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
        (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF ∧
      (code = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi vmF.mem m'.1.1 (X64ServingHost.LazyReader.ReadMap C) ∧ m'.2 = .of vmF) ∧
      (code = .outOfCompute → SyscallsMetered sys → m'.2 = .of vmF ∨ ∃ v,
        packedSemantics.runFuel (T.ir o) sys fuel vm = .halt .outOfCompute v ∧
        X64HostOracle.HostSide.of v = .of vmF ∧ X64Safe.CallTrace host.machine (T.ir o) sys vm m m' v)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  image_x64_policy_ends T o hcode hsys host hvm hm hrun

/-- The x86-64 image returns with `Reads`, unless the interpreter reports
    out-of-compute with positive CU. The stronger memory and host-side
    conclusions on the return branch require `SyscallsMetered sys`. Then
    success gives the final memory and host side. On out-of-compute the
    host side agrees or a `CallTrace` witnesses the terminal syscall in
    this execution. `order` may be any layout hint. -/
theorem image_x64_ends (T : Text) (o : OptPreset) {order : Array UInt32} (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState} (hvm : T.Starts vm) (hm : X64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
        (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF ∧
      (code = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi vmF.mem m'.1.1 ∧ m'.2 = .of vmF) ∧
      (code = .outOfCompute → SyscallsMetered sys → m'.2 = .of vmF ∨ ∃ v,
        packedSemantics.runFuel (T.ir o) sys fuel vm = .halt .outOfCompute v ∧
        X64HostOracle.HostSide.of v = .of vmF ∧ X64Safe.CallTrace host.machine (T.ir o) sys vm m m' v)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  image_x64_policy_ends T o hcode hsys host hvm hm hrun

/-- **x86-64**, what the caller reads in the context alone. -/
theorem image_x64 (T : Text) (o : OptPreset) {order : Array UInt32} (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState} (hvm : T.Starts vm) (hm : X64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
        (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  (image_x64_ends T o hcode hsys host hvm hm hrun).imp_left fun ⟨k, m', h1, h2, h3, h4, _⟩ => ⟨k, m', h1, h2, h3, h4⟩

/-- **ARM64**, for any table policy `policy` (including lazy-read tables where unopened rows start at `ro_len = 0`). -/
theorem image_arm64_policy_ends {policy : X64HostOracle.HostLayout → GuestMem → Prop}
    (T : Text) (o : OptPreset) {order : Array UInt32} {s : Arm64AdequacyBundle.Arm64Site}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys policy)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState} (hvm : T.Starts vm) (hm : Arm64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
        (Arm64AdequacyBundle.readRetR0 s m') code vmF ∧
      (code = .ok → SyscallsMetered sys → Arm64ProgramSim.HostReads host.env vmF.mem m'.1 policy ∧ m'.2 = .of vmF)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  rw [compileFor_arm64] at hcode
  have A := Arm64TargetCompile.pipeline_adequate (policy := policy) T.hcfg T.ok T.small (some o) order (T.canon o).laid hcode
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hrun
  obtain ⟨h1, h2, -⟩ := T.header o
  revert hm; revert host
  rw [← h1, ← h2]
  intro host hm
  rcases packedSegmentSim_whole_run (A.sim s host hsys) fuel vm m (A.accepts s host hsys (T.entry_state o hvm) hm) hv with ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
    refine .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, fun _ => r5, r6⟩ obs, fun e hq => ?_⟩
    subst e
    obtain ⟨f1, f2⟩ := A.final s host hsys hh
    exact ⟨by rw [← obs.2.2.2.1]; exact f1, f2.trans (T.returns o hsys hq (.inl rfl) hvm hrun hv)⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- **ARM64 with lazy-read external account tables (`SkewTableOk C`).** Every compiled program executed under a lazy-read host matches sBPF guest semantics over the full underlying account bytes, with initially soft-closed (`ro_len = 0`) rows opened on demand. -/
theorem image_arm64_skew_lazy_ends (C : X64HostOracle.Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {s : Arm64AdequacyBundle.Arm64Site}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys (X64HostOracle.SkewTableOk C))
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState} (hvm : T.Starts vm) (hm : Arm64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
        (Arm64AdequacyBundle.readRetR0 s m') code vmF ∧
      (code = .ok → SyscallsMetered sys → Arm64ProgramSim.HostReads host.env vmF.mem m'.1 (X64HostOracle.SkewTableOk C) ∧ m'.2 = .of vmF)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  image_arm64_policy_ends T o hcode hsys host hvm hm hrun

/-- **ARM64**, the same. The compiler gives no image where a branch would not reach, and the C interface answers that with a status that is not 0. A halting callback must report a nonzero status, so every successful return preserves the guest memory and return data. -/
theorem image_arm64_ends (T : Text) (o : OptPreset) {order : Array UInt32} {s : Arm64AdequacyBundle.Arm64Site}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState} (hvm : T.Starts vm) (hm : Arm64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
        (Arm64AdequacyBundle.readRetR0 s m') code vmF ∧
      (code = .ok → SyscallsMetered sys → Arm64ProgramSim.HostReads host.env vmF.mem m'.1 ∧ m'.2 = .of vmF)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  image_arm64_policy_ends T o hcode hsys host hvm hm hrun

/-- **ARM64**, what the caller reads in the context alone. -/
theorem image_arm64 (T : Text) (o : OptPreset) {order : Array UInt32} {s : Arm64AdequacyBundle.Arm64Site}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState} (hvm : T.Starts vm) (hm : Arm64AdequacyBundle.Entered host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
        (Arm64AdequacyBundle.readRetR0 s m') code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  (image_arm64_ends T o hcode hsys host hvm hm hrun).imp_left fun ⟨k, m', h1, h2, h3, h4, _⟩ => ⟨k, m', h1, h2, h3, h4⟩

/-- **Any verified backend.** What its image of a program does when a host that meets the contract calls it, in the backend's own words for a return. x86-64 (`X64Safe.targetIn`) and ARM64
    (`Arm64Safe.targetIn`) are the two there are. -/
theorem image_on {Arch MState : Type} (vt : VerifiedTarget Arch MState packedSemantics) (T : Text) (o : OptPreset) {s : Arch} (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : MState} (hvm : T.Starts vm) (hm : vt.adequacy.abiEntryRel host vm m) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN (vt.hostMachine host) k m m' ∧ vt.adequacy.atCleanReturn s m' ∧
      Reads (vt.adequacy.readExitCode s m') (vt.adequacy.readRemCu s m') (vt.adequacy.readHaltPc s m') (vt.adequacy.readRetR0 s m') code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hrun
  have e := vt.adequacy.sim_accepts_abi_entry s _ _ sys host (T.wf o) (T.canon o) hsys hcode vm m (T.entry_state o hvm) hm
  rcases verifiedTarget_whole_run s _ _ sys host (T.wf o) (T.canon o) hsys hcode fuel vm m e hv with ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := vt.adequacy.sim_observes_halt s _ _ sys host (T.wf o) (T.canon o) hsys hcode _ _ _ hh
    exact .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- **The images the C interface returns are those of the two backends**: on x86-64 always, on ARM64 whenever there is one. -/
theorem compileFor_targets (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) :
    (∀ s, compileFor 2 order ir plan = (X64Safe.targetIn fun _ => order).compile s ir plan) ∧
      ∀ s, (compileFor 1 order ir plan).code.size ≠ 0 → compileFor 1 order ir plan = (Arm64Safe.targetIn fun _ => order).compile s ir plan :=
  ⟨fun _ => rfl, fun s h => (Arm64Safe.target_image s (fun _ => order) h).1⟩

/-! ## The export -/

section
variable {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer arch : UInt32} {textVaddr : UInt64}
  {maxCallDepth stackFrameSize : UInt32} {syscallKeys funcKeysAndPcs order : ByteArray}

/-- **What a status of 0 means**: the text verifies once its calls are resolved, there are bytes, and they are the image `compileFor` makes of the program a pipeline makes
    of it, whatever the layout hint. `image_x64` and `image_arm64` say what running that image does. -/
theorem registries_export (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).1 = 0) :
    ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧
      T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver syscallKeys funcKeysAndPcs code ∧
      (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).2 =
        (compileFor arch (orderOf order) (T.ir o) (planFor (T.ir o))).code ∧
      (compileFor arch (orderOf order) (T.ir o) (planFor (T.ir o))).code.size ≠ 0 := by
  rw [compileCodeWithRegistriesCAbiPresetWorkers_def] at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none => rw [hv] at hOk; exact absurd (show (-2 : Int64).toUInt64 = 0 from hOk) (by decide)
  | some ver =>
  rw [hv] at hOk
  dsimp only at hOk ⊢
  obtain ⟨ver', prog, hv', hp, hb, hz⟩ := compileCodeWithConfigCAbiPresetWorkers_image hOk
  obtain rfl : ver = ver' := Option.some.inj (hv.symm.trans hv')
  exact ⟨⟨ver, _, _, _, prog, hp, mkAgaveConfig_targetWf _ _ _ hdepth hdepth' hframe, by rw [Trjitt.LegacyRegistry.resolveLegacyCalls_size]; exact hslots⟩,
    rfl, rfl, rfl, rfl, hb, hz⟩

end

#trjitt_verify_axioms image_x64_policy_ends
#trjitt_verify_axioms image_x64_skew_lazy_ends
#trjitt_verify_axioms image_x64_ends
#trjitt_verify_axioms image_arm64_policy_ends
#trjitt_verify_axioms image_arm64_skew_lazy_ends
#trjitt_verify_axioms image_arm64_ends
#trjitt_verify_axioms image_on
#trjitt_verify_axioms compileFor_targets
#trjitt_verify_axioms image_x64
#trjitt_verify_axioms image_arm64
#trjitt_verify_axioms registries_export

end Trjitt.ExportsProved
