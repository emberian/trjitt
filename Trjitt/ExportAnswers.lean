-- SPDX-License-Identifier: Apache-2.0
import Trjitt.FaultObsProved
import Trjitt.Backend.X64SkewWholeWitness
import Trjitt.Backend.Arm64SkewWholeTouched

/-!
# What a compile call answers, for any bytes

`registries_answer_x64` and `registries_answer_arm64`: the call that a host makes for a program either refuses and gives no
bytes, or it gives an image, and every return of that image is right. "Every" needs a host that answers the same way each time
(`DetX64Contract`, `DetContract`), since a machine step is a relation. With such a host there is one return, and it is the one
of `image_x64_policy_ends` and `image_arm64_policy_ends`. The rule for memory tables (`policy`) is free, so whole accounts and
accounts that open when they are first read are both covered. `concreteX64LazyHost_det` and `concreteLazyHost_det` are such hosts.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports
open Trjitt.Backend.TargetCfgSim

section
variable {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer arch : UInt32} {textVaddr : UInt64}
  {maxCallDepth stackFrameSize : UInt32} {gaps : UInt8} {syscallKeys funcKeysAndPcs order : ByteArray}

/-- A call that refuses gives no bytes. No premise on any argument. -/
theorem registries_refused
    (h : (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs order).1 ≠ 0) :
    (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs order).2 = .empty := by
  rw [compileCodeWithRegistriesCAbiPresetWorkers_def] at h ⊢
  split at h
  · rfl
  dsimp only at h ⊢
  unfold compileCodeWithConfigCAbiPresetWorkers at h ⊢
  split at h
  · rfl
  dsimp only at h ⊢
  split at h
  · rfl
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
  · exact absurd rfl h

end

/-! ## x86-64 -/

section
open X64AdequacyBundle X64DetStep
open X64OpSimCall (oracleEnv)

/-- **Every return of an x86-64 image is right**, for a host that answers the same way each time. The run of the interpreter
    halts for a reason of its own, not at the bound `fuel`. -/
theorem image_x64_every {policy : X64HostOracle.HostLayout → GuestMem → Prop} (T : Text) (o : OptPreset) {order : Array UInt32} (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hq : SyscallsMetered sys)
    (host : Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys policy) (hD : DetX64Contract host.call)
    {map0 : ZellicX86.PageNum → Option ZellicX86.Mapping} (hx : NoExecOutside s.arch.profile.feat (oracleEnv s.abi) map0)
    (hra : ¬ (s.abi.codeBase.toNat ≤ s.abi.retAddr.toNat ∧ s.abi.retAddr.toNat < s.abi.codeBase.toNat + s.abi.codeLen))
    {fuel : Nat} {vm vmF : VmState} {ec : ExitCode} {m : HostedState} (hvm : T.Starts vm) (hm : Entered host vm m) (hfix : MapFixed map0 m.1.1)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt ec vmF) (real : ec = .outOfCompute → vmF.cu ≤ 0) :
    ∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ X64Adequacy.atCleanReturn s.abi t.1.1 ∧
      ∀ k' t', StepN host.machine k' m t' → X64Adequacy.atCleanReturn s.abi t'.1.1 →
        k' = k ∧ t' = t ∧
        Reads (X64Adequacy.readExitCode s.abi t'.1.1) (X64Adequacy.readRemCu s.abi t'.1.1) (X64Adequacy.readHaltPc s.abi t'.1.1)
          (X64Adequacy.readRetR0 s.abi t'.1.1) ec vmF ∧
        (ec = .ok → X64ProgramMem.HostReads s.abi vmF.mem t'.1.1 policy ∧ t'.2 = .of vmF) := by
  rcases image_x64_policy_ends T o hcode hsys host hvm hm hrun with ⟨k, t, hk, run, ret, r, fin, _⟩ | ⟨e, h⟩
  · refine ⟨k, t, hk, run, ret, fun k' t' run' ret' => ?_⟩
    obtain ⟨rfl, rfl⟩ := x64_det_unique_return s.arch hD host.wf hx hra hfix run' run ret' ret
    exact ⟨rfl, rfl, r, fun e => fin e hq⟩
  · exact absurd (real e) h

/-- **What the compile call answers on x86-64, for any bytes.** -/
theorem registries_answer_x64 (workers : UInt32) (o : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (textVaddr : UInt64)
    (maxCallDepth stackFrameSize : UInt32) (syscallKeys funcKeysAndPcs order : ByteArray)
    (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23) :
    let r := compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order
    (r.1 ≠ 0 ∧ r.2 = .empty) ∨
    (r.1 = 0 ∧ ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧
      T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver syscallKeys funcKeysAndPcs code ∧
      ∃ art : CompiledArtifact, r.2 = art.code ∧ art.code.size ≠ 0 ∧
      ∀ {policy : X64HostOracle.HostLayout → GuestMem → Prop} {s : Site} {sys : SyscallHandler}, TargetSyscallWf sys → SyscallsMetered sys → ∀ (host : Host s art T.ver T.cfg sys policy), DetX64Contract host.call →
        ∀ {map0 : ZellicX86.PageNum → Option ZellicX86.Mapping}, NoExecOutside s.arch.profile.feat (oracleEnv s.abi) map0 →
        ¬ (s.abi.codeBase.toNat ≤ s.abi.retAddr.toNat ∧ s.abi.retAddr.toNat < s.abi.codeBase.toNat + s.abi.codeLen) →
        ∀ {fuel : Nat} {vm vmF : VmState} {ec : ExitCode} {m : HostedState}, T.Starts vm → Entered host vm m → MapFixed map0 m.1.1 →
          Sbpf.runFuel T.prog sys fuel vm = .halt ec vmF → (ec = .outOfCompute → vmF.cu ≤ 0) →
          ∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ X64Adequacy.atCleanReturn s.abi t.1.1 ∧
            ∀ k' t', StepN host.machine k' m t' → X64Adequacy.atCleanReturn s.abi t'.1.1 →
              k' = k ∧ t' = t ∧
              Reads (X64Adequacy.readExitCode s.abi t'.1.1) (X64Adequacy.readRemCu s.abi t'.1.1) (X64Adequacy.readHaltPc s.abi t'.1.1)
                (X64Adequacy.readRetR0 s.abi t'.1.1) ec vmF ∧
              (ec = .ok → X64ProgramMem.HostReads s.abi vmF.mem t'.1.1 policy ∧ t'.2 = .of vmF)) := by
  intro r
  by_cases h : r.1 = 0
  · obtain ⟨T, h1, h2, h3, h4, bytes, hn⟩ := registries_export hdepth hdepth' hframe hslots h
    have fit := (registries_export_x64_size h).2
    rw [bytes] at fit
    exact .inr ⟨h, T, h1, h2, h3, h4, _, bytes, hn, fun hsys hq host hD _ hx hra _ _ _ _ _ hvm hm hfix hrun real =>
      image_x64_every T o fit hsys hq host hD hx hra hvm hm hfix hrun real⟩
  · exact .inl ⟨h, registries_refused h⟩

end

/-! ## ARM64 -/

section
open Arm64AdequacyBundle Arm64SkewWholeTouched Arm64HostOracle

/-- **Every return of an ARM64 image is right**, for a host that answers the same way each time. -/
theorem image_arm64_every {policy : X64HostOracle.HostLayout → GuestMem → Prop} (T : Text) (o : OptPreset) {order : Array UInt32} {s : Arm64Site}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hq : SyscallsMetered sys)
    (host : Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys policy) (hD : DetContract host.call)
    (top : host.env.stack.base.toNat + host.env.stack.len < s.fb.toNat + 192 + 16)
    (hra : ¬ (host.env.code.base.toNat ≤ s.ra.toNat ∧ s.ra.toNat < host.env.code.base.toNat + host.env.code.len))
    {fuel : Nat} {vm vmF : VmState} {ec : ExitCode} {m : ArmHostedState} (hvm : T.Starts vm) (hm : Entered host vm m) (hx : ProgOutsideNone host.env m.1.program)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt ec vmF) (real : ec = .outOfCompute → vmF.cu ≤ 0) :
    ∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ atCleanReturn s t ∧
      ∀ k' t', StepN host.machine k' m t' → atCleanReturn s t' →
        k' = k ∧ t' = t ∧
        Reads (readExitCode s t') (readRemCu s t') (readHaltPc s t') (readRetR0 s t') ec vmF ∧
        (ec = .ok → Arm64ProgramSim.HostReads host.env vmF.mem t'.1 policy ∧ t'.2 = .of vmF) := by
  rcases image_arm64_policy_ends T o hcode hsys host hvm hm hrun with ⟨k, t, hk, run, ret, r, fin⟩ | ⟨e, h⟩
  · refine ⟨k, t, hk, run, ret, fun k' t' run' ret' => ?_⟩
    obtain ⟨rfl, rfl⟩ := arm64_det_unique_return hD host.wf host.room top hx hra run' run
      ⟨ret', stepN_oracle_program run'⟩ ⟨ret, stepN_oracle_program run⟩
    exact ⟨rfl, rfl, r, fun e => fin e hq⟩
  · exact absurd (real e) h

/-- **What the compile call answers on ARM64, for any bytes.** -/
theorem registries_answer_arm64 (workers : UInt32) (o : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (textVaddr : UInt64)
    (maxCallDepth stackFrameSize : UInt32) (syscallKeys funcKeysAndPcs order : ByteArray)
    (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23) :
    let r := compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 1 textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order
    (r.1 ≠ 0 ∧ r.2 = .empty) ∨
    (r.1 = 0 ∧ ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧
      T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver syscallKeys funcKeysAndPcs code ∧
      ∃ art : CompiledArtifact, r.2 = art.code ∧ art.code.size ≠ 0 ∧
      ∀ {policy : X64HostOracle.HostLayout → GuestMem → Prop} {s : Arm64Site} {sys : SyscallHandler}, TargetSyscallWf sys → SyscallsMetered sys → ∀ (host : Arm64Host s art T.ver T.cfg sys policy), DetContract host.call →
        host.env.stack.base.toNat + host.env.stack.len < s.fb.toNat + 192 + 16 →
        ¬ (host.env.code.base.toNat ≤ s.ra.toNat ∧ s.ra.toNat < host.env.code.base.toNat + host.env.code.len) →
        ∀ {fuel : Nat} {vm vmF : VmState} {ec : ExitCode} {m : ArmHostedState}, T.Starts vm → Entered host vm m → ProgOutsideNone host.env m.1.program →
          Sbpf.runFuel T.prog sys fuel vm = .halt ec vmF → (ec = .outOfCompute → vmF.cu ≤ 0) →
          ∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ atCleanReturn s t ∧
            ∀ k' t', StepN host.machine k' m t' → atCleanReturn s t' →
              k' = k ∧ t' = t ∧
              Reads (readExitCode s t') (readRemCu s t') (readHaltPc s t') (readRetR0 s t') ec vmF ∧
              (ec = .ok → Arm64ProgramSim.HostReads host.env vmF.mem t'.1 policy ∧ t'.2 = .of vmF)) := by
  intro r
  by_cases h : r.1 = 0
  · obtain ⟨T, h1, h2, h3, h4, bytes, hn⟩ := registries_export hdepth hdepth' hframe hslots h
    exact .inr ⟨h, T, h1, h2, h3, h4, _, bytes, hn, fun hsys hq host hD top hra _ _ _ _ _ hvm hm hx hrun real =>
      image_arm64_every T o hn hsys hq host hD top hra hvm hm hx hrun real⟩
  · exact .inl ⟨h, registries_refused h⟩

end

/-! ## The premises hold together -/

section
open Trjitt.Backend.X64SkewWholeWitness Trjitt.Backend.X64SkewWholeTouched

set_option maxRecDepth 8192 in
/-- A program of three instructions that loads a word of an account, compiled by `Full`, on a host that opens the account when it is read. Every return of its image
    has exit code 0 and the word in `r0`. Nothing is assumed. -/
theorem every_witness_x64 : ∃ (host : X64AdequacyBundle.Host lazySite art T.ver T.cfg defaultSyscallHandler (X64ServingHost.LazyReader.ReadMap cap)) (m : X64AdequacyBundle.HostedState) (k : Nat)
    (t : X64AdequacyBundle.HostedState), StepN host.machine k m t ∧ X64Adequacy.atCleanReturn lazyAbi t.1.1 ∧
      ∀ k' t', StepN host.machine k' m t' → X64Adequacy.atCleanReturn lazyAbi t'.1.1 →
        k' = k ∧ t' = t ∧ X64Adequacy.readExitCode lazyAbi t'.1.1 = 0 ∧ X64Adequacy.readRetR0 lazyAbi t'.1.1 = 0x1122334455667788 := by
  have hlt : art.code.size < lazyAbi.codeLen := by
    have := art_size_lt; show art.code.size < 2 ^ 31 - 4096; omega
  have hroom : X64OpSimCall.StackRoom lazyAbi T.cfg := by
    show 264 + 112 * 1 + 304 ≤ 112 * 1 + 4088; decide
  let host := concreteX64Host (s := lazySite) (art := art) (ver := T.ver) (cfg := T.cfg) cap
    defaultSyscallHandler_registerSyscalls.memory lazyAbi_wf hroom (Nat.le_of_lt hlt) (fun h => nomatch h)
  let m : X64AdequacyBundle.HostedState := ((lazyState art.code, 0), .of vm0)
  have hm : X64AdequacyBundle.Entered host vm0 m :=
    ⟨lazy_abiCall hlt, rfl, ⟨rfl, by decide, ⟨by decide, by decide, by decide⟩⟩, ⟨by decide, by decide⟩⟩
  obtain ⟨k, t, _, run, ret, every⟩ := image_x64_every T .full (order := #[]) (s := lazySite) art_fits defaultSyscallHandler_targetWf defaultSyscallHandler_metered host
    (concreteX64LazyHost_det cap T.ver lazySite.arch.profile (X64OpSimCall.oracleEnv lazySite.abi) defaultSyscallHandler_registerSyscalls.memory)
    (lazyMem_noExecOutside art.code) (by show ¬ (2 ^ 32 ≤ 0x400000 ∧ _); omega) vm0_starts hm (lazyState_mapFixed art.code) guest_runs_ok (fun h => nomatch h)
  exact ⟨host, m, k, t, run, ret, fun k' t' r c =>
    let ⟨e1, e2, h, _⟩ := every k' t' r c
    ⟨e1, e2, h.exit (by decide), h.r0 rfl⟩⟩

end

#trjitt_verify_axioms registries_refused
#trjitt_verify_axioms image_x64_every
#trjitt_verify_axioms every_witness_x64
#trjitt_verify_axioms registries_answer_x64
#trjitt_verify_axioms image_arm64_every
#trjitt_verify_axioms registries_answer_arm64

end Trjitt.ExportsProved
