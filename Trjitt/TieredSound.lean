import Trjitt.TieredProtocol
import Trjitt.ExportsProved
import Trjitt.ExportsTransaction
import Trjitt.Backend.X64LazyExports

/-!
# A program whose code is replaced while it is in use

`TieredProtocol` is about threads and pointers. Here a version is the bytes one call of the compiler's C export returned for the
handle's program: either pipeline, any number of threads, any layout hint (`Export`). `ExportsProved.image_x64` and `image_arm64` say
what running such an image does, and `Reach` says that the image a thread runs is one of them and stays mapped.

* `tiered_schedule_sound_x64`, `tiered_schedule_sound_arm64`: in every state the threads can reach, a call that is inside a compiled
  version runs mapped code, and that code, called on any state the program may start in, comes back with the interpreter's exit code,
  units, halt address and `r0`. The same holds of every call that has come back.
* `tiered_schedule_sound_tx`: for transactions on x86-64 the caller also finds the interpreter's final memory.
* `tiered_with_lazy_x64`: the same handle with its first, `Lazy` version in the model. Every version, that one too, is made from one verified text,
  and is mapped while a call runs it. What a call of the `Lazy` version returns is not said.

Which version a call gets, when compilations start, how long they take, whether they are dropped or fail, and what layout they are given
does not show in any of this.

A handle may start with a version of another kind: on x86-64 `tiered` starts with `Lazy` code. It is `none` in the first three, and nothing is said about
what it computes, since no theorem speaks of a whole run of `Lazy` code; the theorems speak of the calls that ran a compiled version. With no version at all (`TRJITT_HOST_FLAG_ASYNC`) the call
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
    ∃ o order, (compileFor arch order (T.ir o) (planFor (T.ir o))).code = bytes ∧ bytes.size ≠ 0 := by
  obtain ⟨workers, o, order, hOk, rfl⟩ := h
  obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := registries_export I.depth_pos I.depth_lt I.frame_lt I.slots hOk
  obtain rfl := hT.unique ⟨h1, h2, h3, h4⟩
  exact ⟨o, _, h5.symm, by rw [h5]; exact h6⟩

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
    ∀ {s : Arm64AdequacyBundle.Arm64Site} (host : Arm64AdequacyBundle.Arm64Host s art T.ver T.cfg sys) {fuel : Nat} {vmF : VmState} {code : ExitCode}
      {m : Arm64AdequacyBundle.ArmHostedState}, T.Starts vm → Arm64AdequacyBundle.Entered host vm m → Sbpf.runFuel T.prog sys fuel vm = .halt code vmF →
      (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
        Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
          (Arm64AdequacyBundle.readRetR0 s m') code vmF) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

theorem Export.returns_x64 {I : Source} {bytes : ByteArray} (h : Export I 2 bytes) {T : ExportsProved.Text} (hT : I.Text T)
    (hsize : 3 * bytes.size < 2 ^ 31) {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : ReturnsX64 T sys bytes vm := by
  obtain ⟨o, order, rfl, -⟩ := h.image hT
  exact ⟨_, rfl, fun host => fun hvm hm hrun => image_x64 T o hsize hsys host hvm hm hrun⟩

theorem Export.returns_arm64 {I : Source} {bytes : ByteArray} (h : Export I 1 bytes) {T : ExportsProved.Text} (hT : I.Text T)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : ReturnsArm64 T sys bytes vm := by
  obtain ⟨o, order, rfl, hsize⟩ := h.image hT
  exact ⟨_, rfl, fun host => fun hvm hm hrun => image_arm64 T o hsize hsys host hvm hm hrun⟩

/-! ## Transactions: the final memory too -/

open Trjitt.Backend.X64ProgramWitness in
/-- **A call of the image `bytes` on a transaction**: `TxRunsMemAt`, for every processor, wherever the host keeps its memory and whichever accounts are still
    copy-on-write. -/
def ReturnsTx (T : ExportsProved.Text) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (bytes : ByteArray) (vm : VmState) : Prop :=
  TxStarts (liftVerifiedProgramWithRaw T.prog T.text) vm →
    ∀ (arch : X64Arch) (P : X64EntryLive.TxPlacement) (pos fuel : Nat) (code : ExitCode) (vmF : VmState),
      P.Wf T.cfg vm.mem → (P.answers = true → X64OpSimCall.AnswersMem sys T.cfg) → bytes.size < P.codeLen → Sbpf.runFuel T.prog sys fuel vm = .halt code vmF →
        TxRunsMemAt arch P T.ver bytes hsys vm code vmF pos

theorem Export.returns_tx {I : Source} {bytes : ByteArray} (h : Export I 2 bytes) {T : ExportsProved.Text} (hT : I.Text T)
    (hsize : 3 * bytes.size < 2 ^ 31) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (vm : VmState) :
    ReturnsTx T hsys bytes vm := by
  obtain ⟨o, order, rfl, -⟩ := h.image hT
  exact fun S arch _ pos _ _ _ hP hmem hroom hrun => T.tx_runs o order hsys hwf hsize arch hP hmem hroom S pos hrun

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
theorem tiered_schedule_sound_tx {I : Source} {T : ExportsProved.Text} (hT : I.Text T) {sys : SyscallHandler}
    (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) {s : State (Option ByteArray) VmState} (h : Reach (Version I 2) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes → 3 * bytes.size < 2 ^ 31 →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ ReturnsTx T hsys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → 3 * bytes.size < 2 ^ 31 → ReturnsTx T hsys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc hsize => ?_, fun vm bytes hl hsize => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, Export.returns_tx h3 hT hsize hsys hwf vm⟩
  · exact Export.returns_tx (h.served hl) hT hsize hsys hwf vm

/-! ## The `Lazy` version -/

open Trjitt.Backend.X64Lazy in
/-- A version of a handle that starts with `Lazy` code: the program that the preparation returned with status 0, whose blocks are compiled when they are
    first reached, or an exported image. -/
def VersionWithLazy (I : Source) : PackedIrProg ⊕ ByteArray → Prop
  | .inl ir => ∃ r, prepareLazyHost I.code I.startPc I.sbpfVer I.textVaddr I.maxCallDepth I.stackFrameSize 0 I.syscallKeys I.funcKeysAndPcs = r ∧
      r.1[0]! = 0 ∧ r.2.1 = ir
  | .inr bytes => Export I 2 bytes

/-- **Every version of the handle is made from one verified text**, the `Lazy` one too. -/
theorem VersionWithLazy.lazy_text {I : Source} {ir : PackedIrProg} (h : VersionWithLazy I (.inl ir)) {T : ExportsProved.Text} (hT : I.Text T) :
    X64Lazy.LazyText T ir := by
  obtain ⟨_, rfl, h0, rfl⟩ := h
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := X64Lazy.lazy_prepare_export I.depth_pos I.depth_lt I.frame_lt I.slots h0
  obtain rfl := hT.unique ⟨h1, h2, h3, h4⟩
  exact h5

/-- **x86-64, with the `Lazy` version.** In every state that the threads reach, a call that is inside a version runs one that is mapped, and so does every
    call that came back. If the version is an image of `Quick` or `Full`, the call returns what the interpreter computes. If it is the `Lazy` one, its blocks
    are compiled from the same verified text. This does not say what a run of them returns. -/
theorem tiered_with_lazy_x64 {I : Source} {T : ExportsProved.Text} (hT : I.Text T) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : State (PackedIrProg ⊕ ByteArray) VmState} (h : Reach (VersionWithLazy I) s) :
    (∀ t vm g, s.who t = .running vm g → (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧
      (∀ bytes, (s.gens g).code = .inr bytes → 3 * bytes.size < 2 ^ 31 → ReturnsX64 T sys bytes vm) ∧
      ∀ ir, (s.gens g).code = .inl ir → X64Lazy.LazyText T ir) ∧
    (∀ vm bytes, (vm, some (.inr bytes)) ∈ s.log → 3 * bytes.size < 2 ^ 31 → ReturnsX64 T sys bytes vm) ∧
    ∀ vm ir, (vm, some (.inl ir)) ∈ s.log → X64Lazy.LazyText T ir := by
  refine ⟨fun t vm g ht => ?_, fun vm bytes hl hsize => ?_, fun vm ir hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    refine ⟨h1, h2, fun bytes hc hsize => ?_, fun ir hc => ?_⟩ <;> rw [hc] at h3
    · exact Export.returns_x64 h3 hT hsize hsys vm
    · exact h3.lazy_text hT
  · exact Export.returns_x64 (h.served hl) hT hsize hsys vm
  · exact VersionWithLazy.lazy_text (h.served hl) hT

#trjitt_verify_axioms tiered_with_lazy_x64
#trjitt_verify_axioms tiered_schedule_sound_tx
#trjitt_verify_axioms tiered_schedule_sound_x64
#trjitt_verify_axioms tiered_schedule_sound_arm64

end Trjitt.Tiered
