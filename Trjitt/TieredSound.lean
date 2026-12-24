import Trjitt.TieredProtocol
import Trjitt.ExportsProved
import Trjitt.Backend.X64TxRun

/-!
# A program whose code is replaced while it is in use

`TieredProtocol` is about threads and pointers. Here a version is the bytes one call of the compiler's C export returned for the
handle's program: either pipeline, any number of threads, any layout hint (`Export`). `ExportsProved.image_x64` and `image_arm64` say
what running such an image does, and `Reach` says that the image a thread runs is one of them and stays mapped.

* `tiered_schedule_sound_x64`, `tiered_schedule_sound_arm64`: in every state the threads can reach, a call that is inside a compiled
  version runs mapped code, and that code, called on any state the program may start in, comes back with the interpreter's exit code,
  units, halt address and `r0`. The same holds of every call that has come back.
* `tiered_schedule_sound_tx`: for transactions on x86-64 the caller also finds the interpreter's final memory.

Which version a call gets, when compilations start, how long they take, whether they are dropped or fail, and what layout they are given
does not show in any of this.

A handle may start with a version of another kind: on x86-64 `tiered` starts with `Lazy` code. It is `none` here, and nothing is said about
what it computes; the theorems speak of the calls that ran a compiled version. With no version at all (`TRJITT_HOST_FLAG_ASYNC`) the call
returns `TRJITT_HOST_NOT_READY`, and the caller interprets the program.
-/

set_option autoImplicit false

namespace Trjitt.Tiered

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved
open Trjitt.Backend.TargetCfgSim

/-! ## The versions of one handle -/

/-- What a handle was made from: the arguments of `trjitt_host_compile_with_registries`. -/
structure Source where
  code           : ByteArray
  startPc        : UInt64
  sbpfVer        : UInt32
  textVaddr      : UInt64
  maxCallDepth   : UInt32
  stackFrameSize : UInt32
  syscallKeys    : ByteArray
  funcKeysAndPcs : ByteArray
  depth_pos : 0 < maxCallDepth.toNat
  depth_lt  : maxCallDepth.toNat < 2 ^ 31
  frame_lt  : stackFrameSize.toNat < 2 ^ 31
  slots     : code.size / 8 < 2 ^ 23

/-- The export the C calls. -/
abbrev Source.compile (I : Source) (arch workers : UInt32) (o : OptPreset) (order : ByteArray) : UInt64 × ByteArray :=
  compileCodeWithRegistriesCAbiPresetWorkers workers o I.code I.startPc I.sbpfVer arch I.textVaddr I.maxCallDepth I.stackFrameSize 0 I.syscallKeys
    I.funcKeysAndPcs order

/-- The export returned these bytes with status 0. -/
def Export (I : Source) (arch : UInt32) (bytes : ByteArray) : Prop :=
  ∃ workers o order, (I.compile arch workers o order).1 = 0 ∧ (I.compile arch workers o order).2 = bytes

/-- A version of the handle: an exported image, or a first version of another kind. -/
def Version (I : Source) (arch : UInt32) : Option ByteArray → Prop
  | none => True
  | some bytes => Export I arch bytes

/-- The text the handle's arguments stand for. -/
structure Source.Text (I : Source) (T : ExportsProved.Text) : Prop where
  ver   : Sbpf.Version.ofFlags I.sbpfVer = some T.ver
  cfg   : T.cfg = mkAgaveConfig I.textVaddr I.maxCallDepth I.stackFrameSize 0
  entry : T.entry = I.startPc.toNat
  text  : T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver I.syscallKeys I.funcKeysAndPcs I.code

/-- There is only one. -/
theorem Source.Text.unique {I : Source} {T U : ExportsProved.Text} (h : I.Text T) (k : I.Text U) : T = U := by
  obtain ⟨ver, cfg, text, entry, prog, ok, hcfg, small⟩ := T
  obtain ⟨ver', cfg', text', entry', prog', ok', hcfg', small'⟩ := U
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := k
  simp only at h1 h2 h3 h4 k1 k2 k3 k4
  obtain rfl : ver = ver' := Option.some.inj (h1.symm.trans k1)
  subst h2 h3 h4 k2 k3 k4
  obtain rfl : prog = prog' := Except.ok.inj (ok.symm.trans ok')
  rfl

/-- Every exported image is `compileFor`'s, for the handle's one text. -/
theorem Export.image {I : Source} {arch : UInt32} {bytes : ByteArray} (h : Export I arch bytes) {T : ExportsProved.Text} (hT : I.Text T) :
    ∃ o order, (compileFor arch order (T.ir o) (planFor (T.ir o))).code = bytes := by
  obtain ⟨workers, o, order, hOk, rfl⟩ := h
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := registries_export I.depth_pos I.depth_lt I.frame_lt I.slots hOk
  obtain rfl := hT.unique ⟨h1, h2, h3, h4⟩
  exact ⟨o, _, h5.symm⟩

/-- A handle with an exported version has a text: it verified. -/
theorem Export.text {I : Source} {arch : UInt32} {bytes : ByteArray} (h : Export I arch bytes) : ∃ T, I.Text T := by
  obtain ⟨workers, o, order, hOk, -⟩ := h
  obtain ⟨U, h1, h2, h3, h4, -⟩ := registries_export I.depth_pos I.depth_lt I.frame_lt I.slots hOk
  exact ⟨U, h1, h2, h3, h4⟩

/-! ## What a call of a version returns -/

/-- **A call of the image `bytes` on x86-64 returns what the interpreter computes**, on every host that meets the contract, from every state the
    program may start in and for every run of the interpreter that ends. The last case is a step bound that ran out before the units did. -/
def ReturnsX64 (T : ExportsProved.Text) (sys : SyscallHandler) (bytes : ByteArray) (vm : VmState) : Prop :=
  ∃ art : CompiledArtifact, art.code = bytes ∧
    ∀ {s : X64AdequacyBundle.Site} (host : X64AdequacyBundle.Host s art T.ver T.cfg sys) {fuel : Nat} {vmF : VmState} {code : ExitCode}
      {m : X64AdequacyBundle.HostedState}, T.Starts vm → X64AdequacyBundle.Entered host vm m → Sbpf.runFuel T.prog sys fuel vm = .halt code vmF →
      (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
        Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
          (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- The same on ARM64. -/
def ReturnsArm64 (T : ExportsProved.Text) (sys : SyscallHandler) (bytes : ByteArray) (vm : VmState) : Prop :=
  ∃ art : CompiledArtifact, art.code = bytes ∧
    ∀ {s : Arm64AdequacyBundle.Arm64Site}, Arm64AdequacyBundle.codeFits s art →
    ∀ (host : Arm64AdequacyBundle.Arm64Host s art T.ver T.cfg sys) {fuel : Nat} {vmF : VmState} {code : ExitCode}
      {m : Arm64AdequacyBundle.ArmHostedState}, T.Starts vm → Arm64AdequacyBundle.Entered host vm m → Sbpf.runFuel T.prog sys fuel vm = .halt code vmF →
      (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
        Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
          (Arm64AdequacyBundle.readRetR0 s m') code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

theorem Export.returns_x64 {I : Source} {bytes : ByteArray} (h : Export I 2 bytes) {T : ExportsProved.Text} (hT : I.Text T)
    (hsize : 3 * bytes.size < 2 ^ 31) {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : ReturnsX64 T sys bytes vm := by
  obtain ⟨o, order, rfl⟩ := h.image hT
  exact ⟨_, rfl, fun host => fun hvm hm hrun => image_x64 T o hsize hsys host hvm hm hrun⟩

theorem Export.returns_arm64 {I : Source} {bytes : ByteArray} (h : Export I 1 bytes) {T : ExportsProved.Text} (hT : I.Text T)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : ReturnsArm64 T sys bytes vm := by
  obtain ⟨o, order, rfl⟩ := h.image hT
  exact ⟨_, rfl, fun hfit host => fun hvm hm hrun => image_arm64 T o hfit hsys host hvm hm hrun⟩

/-! ## Transactions: the final memory too -/

open Trjitt.Backend.X64ProgramWitness Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64PlannerCover in
/-- **An image of either pipeline with any layout hint, on a transaction**, for every version: the C caller finds the interpreter's result, and after
    `ok` its final memory, the accounts included. -/
theorem _root_.Trjitt.ExportsProved.Text.tx_runs (T : ExportsProved.Text) (o : OptPreset) (order : Array UInt32) (hcfg : T.cfg = .forVersion T.ver)
    (entered : ((T.ir o).getSlot (T.ir o).entryPc == .empty) = false)
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch) {sys : SyscallHandler}
    (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (cow : Nat → Bool) {fuel : Nat} {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw T.prog T.text) vm) (pos : Nat) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    TxRunsMem arch (T.ir o) (planIn order (T.ir o)) hsys cow vm code vmF pos := by
  obtain ⟨h1, h2, h3⟩ := T.header o
  obtain ⟨hv, hc, -, -⟩ := verifyProgramWithConfig_raw_operandOk T.ok
  have hcode' : 3 * (X64Emit.compileX64 (T.ir o) (planIn order (T.ir o))).code.size < 2 ^ 31 := by
    rw [← X64Safe.compileIn_eq]; exact hcode
  have small : (X64Emit.compileX64 (T.ir o) (planIn order (T.ir o))).code.size < 2 ^ 31 - 4096 := by omega
  have W := X64Safe.canon_fits order (T.wf o) hcode'
  have C := X64PlannedCover.covered_of_planned (T.wf o) (buildBlockBoundsCfg_callFlagsWf (T.ir o)) W.1 entered W.2
  have F := stackFacts_forVersion (h2.trans hcfg) h1
  obtain ⟨he, hm, hs, hw, hr⟩ := S
  have start : T.Starts vm := ⟨he.regsWf, he.pc, he.frames⟩
  have ev : (T.ir o).version = (liftVerifiedProgramWithRaw T.prog T.text).version := h1.trans hv.symm
  have ec : (T.ir o).cfg = (liftVerifiedProgramWithRaw T.prog T.text).cfg := h2.trans hc.symm
  have S' : TxBegins (T.ir o) vm := ⟨T.entry_state o start, by rw [ev]; exact hm, by rw [ec]; exact hs, hw, by rw [ec]; exact hr⟩
  obtain ⟨v, hv, q1, q2, -, q4, q5⟩ := T.runs o hwf start hrun
  exact TxRunsMem.congr (checked_tx_run_mem C small F arch hsys hwf cow fuel S' pos hv) q1.symm q2.symm q4.symm fun e => (q5 e).symm

open Trjitt.Backend.X64ProgramWitness Trjitt.Backend.X64PlannerCover in
/-- **A call of the image `bytes` on a transaction**: `TxRunsMem`, for every processor, whichever accounts are still copy-on-write. `entered`: the
    pipeline left an instruction at the entry. -/
def ReturnsTx (T : ExportsProved.Text) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (bytes : ByteArray) (vm : VmState) : Prop :=
  ∃ o order, (X64Emit.compileX64 (T.ir o) (planIn order (T.ir o))).code = bytes ∧
    (((T.ir o).getSlot (T.ir o).entryPc == .empty) = false → TxBegins (liftVerifiedProgramWithRaw T.prog T.text) vm →
      ∀ (arch : X64Arch) (cow : Nat → Bool) (pos fuel : Nat) (code : ExitCode) (vmF : VmState), Sbpf.runFuel T.prog sys fuel vm = .halt code vmF →
        TxRunsMem arch (T.ir o) (planIn order (T.ir o)) hsys cow vm code vmF pos)

theorem Export.returns_tx {I : Source} {bytes : ByteArray} (h : Export I 2 bytes) {T : ExportsProved.Text} (hT : I.Text T) (hcfg : T.cfg = .forVersion T.ver)
    (hsize : 3 * bytes.size < 2 ^ 31) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (vm : VmState) :
    ReturnsTx T hsys bytes vm := by
  obtain ⟨o, order, rfl⟩ := h.image hT
  exact ⟨o, order, by rw [← X64Safe.compileIn_eq]; rfl, fun he S arch cow pos fuel code vmF hrun => T.tx_runs o order hcfg he hsize arch hsys hwf cow S pos hrun⟩

/-! ## Every call, whatever the schedule -/

/-- **x86-64.** `s` is any state that any number of threads reach by calling the handle while versions are compiled, dropped, published, closed and
    unmapped in any order. -/
theorem tiered_schedule_sound_x64 {I : Source} {T : ExportsProved.Text} (hT : I.Text T) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : State (Option ByteArray) VmState} (h : Reach (Version I 2) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes → 3 * bytes.size < 2 ^ 31 →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ ReturnsX64 T sys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → 3 * bytes.size < 2 ^ 31 → ReturnsX64 T sys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc hsize => ?_, fun vm bytes hl hsize => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, Export.returns_x64 h3 hT hsize hsys vm⟩
  · exact Export.returns_x64 (h.served hl) hT hsize hsys vm

/-- **ARM64**, the same. -/
theorem tiered_schedule_sound_arm64 {I : Source} {T : ExportsProved.Text} (hT : I.Text T) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : State (Option ByteArray) VmState} (h : Reach (Version I 1) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ ReturnsArm64 T sys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → ReturnsArm64 T sys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc => ?_, fun vm bytes hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, Export.returns_arm64 h3 hT hsys vm⟩
  · exact Export.returns_arm64 (h.served hl) hT hsys vm

/-- **x86-64, on transactions**, with the final memory of the accounts. -/
theorem tiered_schedule_sound_tx {I : Source} {T : ExportsProved.Text} (hT : I.Text T) (hcfg : T.cfg = .forVersion T.ver) {sys : SyscallHandler}
    (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) {s : State (Option ByteArray) VmState} (h : Reach (Version I 2) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes → 3 * bytes.size < 2 ^ 31 →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ ReturnsTx T hsys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → 3 * bytes.size < 2 ^ 31 → ReturnsTx T hsys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc hsize => ?_, fun vm bytes hl hsize => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, Export.returns_tx h3 hT hcfg hsize hsys hwf vm⟩
  · exact Export.returns_tx (h.served hl) hT hcfg hsize hsys hwf vm

#trjitt_verify_axioms Trjitt.ExportsProved.Text.tx_runs
#trjitt_verify_axioms tiered_schedule_sound_tx
#trjitt_verify_axioms tiered_schedule_sound_x64
#trjitt_verify_axioms tiered_schedule_sound_arm64

end Trjitt.Tiered
