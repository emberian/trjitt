-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.StructuredImp
import Trjitt.Ir.BaseOffsetFoldWf
import Trjitt.TieredSound
import Trjitt.FaultObsProved
import Trjitt.ElfExportsProved
import Trjitt.AssuranceCapstone
import Trjitt.Decompile.TokenMintBurnBytecode
import Trjitt.Decompile.CKernelVerifiedEmit

/-!
# One statement for every frontend, middle end and target

A source language is a `VerifiedFrontend`, a middle end a `VerifiedFrontend.Pipeline`, a processor a `Target`. `ends` is about
any three of them: a source run that halts is a run of the image on the processor, which comes back to the host with the exit
code, the units, the place and `r0` of the source run, and after `ok` with its memory and its return data.

* `Target`: what the three backends have in common, to the final memory. `x64`, `arm64`, `rv64` are the three.
* `ends`: the statement. `sbpf_ends` is it for sBPF text and `structuredImp_ends` for `StructuredImp`. In both the middle end
  and the target are free: `Pipeline.house` puts the base-offset fold and value numbering before a pipeline and known bits and
  the loop pass behind it.
* `preset_x64`, `preset_arm64`, `elf_x64`, `elf_arm64`: with a pipeline for the middle end the image is the one the C interface
  returns, for a text and for a relocated ELF. The ELF export tests the size of an x86-64 image itself, so `elf_x64` asks for
  status 0 and nothing about the bytes.
* `Returns`, `tiered_x64`, `tiered_arm64`, `tiered_with_lazy`: a program whose code is replaced while it is in use, with the
  memory and the return data, and with no premise on the size of an image.
* `kind_image`, `exported_kind_x64`, `exported_kind_arm64`: synthesized code on any target behind any middle end.
* `Kernel.mintTo_c_deployed`, `Kernel.burn_c_deployed`: the function in the emitted C header, the kernel in Lean and the
  deployed SPL Token program, as one statement.

What is not here, because the parts do not meet yet. A run of `Lazy` or `Compact` code: `X64LazyWholeRun` composes block
simulations that only a three-instruction program has. The spanning-tree meter on ARM64: `Arm64Meter.emit` is proved and no
compiler calls it. The fault fields a host reads: `FaultObsProved` proves the place of a fault from the halt PC the machine
wrote, and that `Fault.audit` judges any fields rightly, not that the machine wrote the right ones: `X64Adequacy.HaltRel` and
`Arm64Live.Observed`, through which every exit is proved, do not carry them. Token-2022 and Whirlpool: their bytecode theorems are in
configurations of the VM that differ from each other and from the token program's.
-/

set_option autoImplicit false

/-! ## 0. Middle ends -/

namespace Trjitt.VerifiedFrontend.Pipeline
open Sbpf Ir Ir.GeneralMiddleend

/-- The pipeline keeps the version, the configuration, the number of slots and the text of a program. -/
def Headed (M : Pipeline) : Prop := ∀ p, SameHeader (M.pass.run p) p

theorem Headed.preset (o : OptPreset) : (preset o).Headed := fun p => (OptPreset.header o p).1

theorem Headed.prepend {M : Pipeline} (h : M.Headed) {q : VerifiedPackedPass packedSemantics.runFuel}
    {pres : ∀ i, TargetIrWf i → Fresh i → TargetIrWf (q.run i) ∧ Fresh (q.run i)} (hq : ∀ p, SameHeader (q.run p) p) :
    (M.prepend q pres).Headed := fun p => (h (q.run p)).trans (hq p)

theorem Headed.append {M : Pipeline} (h : M.Headed) {q : VerifiedPackedPass packedSemantics.runFuel}
    {pres : ∀ i, TargetIrWf i → TargetIrWf (q.run i)} (hq : ∀ p, SameHeader (q.run p) p) :
    (M.append q pres).Headed := fun p => (hq (M.pass.run p)).trans (h p)

/-- **Every pass there is, in the order each is made for**: the base-offset fold and value numbering while nothing is fused, a
    pipeline, then known bits and the loop pass on what it fused. -/
def house (o : OptPreset) : Pipeline :=
  ((((preset o).prepend cfgGvnConstPropPass fun i h f => ⟨cfgGvnConstPropPass_targetIrWf i h, cfgGvnConstPropPass_fresh i f⟩).prepend
    BaseOffsetFold.baseOffsetFoldPass offsets_wf).append knownBitsElidePass bits_wf).append LoopLicm.loopLicmPass licm_wf

theorem house_run (o : OptPreset) (p : PackedIrProg) : (house o).pass.run p =
    LoopLicm.loopLicmPass.run (knownBitsElidePass.run (o.pass.run (cfgGvnConstPropPass.run (BaseOffsetFold.baseOffsetFoldPass.run p)))) := rfl

theorem Headed.house (o : OptPreset) : (house o).Headed :=
  (((Headed.preset o).prepend fun p => .of_hdr (cfgGvnConstPropPass_hdr p)).prepend fun p => .of_hdr (BaseOffsetFold.baseOffsetFoldPass_hdr p)).append
    (fun p => .of_hdr (KnownBitsElide.header p)) |>.append fun p => .of_hdr (LoopLicm.header p)

#trjitt_verify_axioms house
#trjitt_verify_axioms Headed.house

end Trjitt.VerifiedFrontend.Pipeline

namespace Trjitt.Unified

open Sbpf Ir Backend Backend.TargetCfgSim
open Backend.X64HostOracle (HostSide)
open ExportsProved (Reads)
open EndToEnd (VmExitObsEq)
open VerifiedFrontend (Pipeline)

/-! ## 1. Targets -/

/-- **A processor and the contract of its host**: how an image is called, and what the host reads when it comes back. No
    compiler is in it. -/
structure Native where
  Site : Type
  State : Type
  Host : Site → CompiledArtifact → Version → AgaveConfig → SyscallHandler → Type
  machine : ∀ {s art ver cfg sys}, Host s art ver cfg sys → HostMachine State
  Entered : ∀ {s art ver cfg sys}, Host s art ver cfg sys → VmState → State → Prop
  Returned : Site → State → Prop
  exit : Site → State → UInt32
  units : Site → State → Int64
  haltPc : Site → State → UInt64
  r0 : Site → State → UInt64
  /-- The guest memory, as the host finds it. -/
  Finds : ∀ {s art ver cfg sys}, Host s art ver cfg sys → GuestMem → State → Prop
  /-- The return data on the host's side. -/
  side : State → HostSide

/-- **A target**: a compiler for a processor. `ends` is the backend's theorem, for every program a backend takes (`TargetIrWf`)
    and every run of it that halts: the image comes back with what the run computes, and after `ok` the host finds the memory of
    the run and has its return data. The other case is a step bound that ran out before the units did. -/
structure Target extends Native where
  compile : PackedIrProg → CompiledArtifact
  /-- What the backend asks of its own image: its size. -/
  Fits : CompiledArtifact → Prop
  ends : ∀ {q : PackedIrProg}, TargetIrWf q → Fits (compile q) → ∀ {s : Site} {sys : SyscallHandler}, TargetSyscallWf sys →
    ∀ (host : Host s (compile q) q.version q.cfg sys) {n : Nat} {vm v : VmState} {code : ExitCode} {m : State},
      EntryState q vm → Entered host vm m → packedSemantics.runFuel q sys n vm = .halt code v →
      (∃ k m', 1 ≤ k ∧ StepN (machine host) k m m' ∧ Returned s m' ∧ Reads (exit s m') (units s m') (haltPc s m') (r0 s m') code v ∧
        (code = .ok → Finds host v.mem m' ∧ side m' = .of v)) ∨ (code = .outOfCompute ∧ ¬ v.cu ≤ 0)

/-- x86-64 on Zellic's model, parameterized by any external-account table policy `policy`
    (including lazy-read policies such as `SkewTableOk C` and `LazyReader.ReadMap C`). -/
def x64NativePolicy (policy : Backend.X64HostOracle.HostLayout → GuestMem → Prop) : Native where
  Site := X64AdequacyBundle.Site
  State := X64AdequacyBundle.HostedState
  Host := fun s art ver cfg sys => X64AdequacyBundle.Host s art ver cfg sys policy
  machine host := host.machine
  Entered host := X64AdequacyBundle.Entered host
  Returned s m := X64Adequacy.atCleanReturn s.abi m.1.1
  exit s m := X64Adequacy.readExitCode s.abi m.1.1
  units s m := X64Adequacy.readRemCu s.abi m.1.1
  haltPc s m := X64Adequacy.readHaltPc s.abi m.1.1
  r0 s m := X64Adequacy.readRetR0 s.abi m.1.1
  Finds := @fun s _ _ _ _ _ mem m => X64ProgramMem.HostReads s.abi mem m.1.1 policy
  side m := m.2

/-- x86-64 on Zellic's model, and the host of `X64AdequacyBundle`. -/
def x64Native : Native := x64NativePolicy Backend.X64HostOracle.TableOk

/-- ARMv8-A on LNSym's model, parameterized by any external-account table policy `policy`
    (including lazy-read policies such as `SkewTableOk C`). -/
def arm64NativePolicy (policy : Backend.X64HostOracle.HostLayout → GuestMem → Prop) : Native where
  Site := Arm64AdequacyBundle.Arm64Site
  State := Arm64AdequacyBundle.ArmHostedState
  Host := fun s art ver cfg sys => Arm64AdequacyBundle.Arm64Host s art ver cfg sys policy
  machine host := host.machine
  Entered host := Arm64AdequacyBundle.Entered host
  Returned := Arm64AdequacyBundle.atCleanReturn
  exit := Arm64AdequacyBundle.readExitCode
  units := Arm64AdequacyBundle.readRemCu
  haltPc := Arm64AdequacyBundle.readHaltPc
  r0 := Arm64AdequacyBundle.readRetR0
  Finds host mem m := Arm64ProgramSim.HostReads host.env mem m.1 policy
  side m := m.2

/-- ARMv8-A on LNSym's model, and the host of `Arm64AdequacyBundle`. -/
def arm64Native : Native := arm64NativePolicy Backend.X64HostOracle.TableOk

/-- RV64IM with its `ecall` services (`Rv64.service`). The guest state is the host's, so what the host finds is that state. -/
def rv64Native : Native where
  Site := Rv64.Site
  State := Rv64.Machine
  Host := Rv64.Host
  machine host := Rv64.hostMachine host
  Entered := @fun _ art _ _ _ _ vm m => m = Rv64.start art vm
  Returned _ := Rv64.atCleanReturn
  exit _ := Rv64.readExitCode
  units _ := Rv64.readRemCu
  haltPc _ := Rv64.readHaltPc
  r0 _ := Rv64.readRetR0
  Finds _ mem m := m.host.vm.mem = mem
  side m := .of m.host.vm

/-- **x86-64** under any external-account table policy `policy`, on Zellic's model. -/
def x64Policy (policy : Backend.X64HostOracle.HostLayout → GuestMem → Prop)
    (order : Array UInt32 := #[]) (workers : Nat := 1) : Target where
  toNative := x64NativePolicy policy
  compile q := compileFor 2 order q (VerifiedFrontend.plan workers q)
  Fits art := 3 * art.code.size < 2 ^ 31
  ends := by
    intro q wf fit s sys hsys host n vm v code m he hm hv
    have A := X64Safe.safeImage (policy := policy) order wf (VerifiedFrontend.canonical workers wf) fit
    rcases packedSegmentSim_whole_run (A.sim s host hsys) n vm m (A.accepts s host hsys he hm) hv with ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
      exact .inl ⟨k, m', hk, hs, r1, ⟨r2, r3, r4, r5, r6⟩, fun e => by subst e; exact A.final s host hsys hh⟩
    · exact .inr ⟨hc, hn⟩

/-- **x86-64** with lazy-read external account tables (`X64ServingHost.LazyReader.ReadMap C`). -/
def x64SkewLazy (C : Backend.X64HostOracle.Capacity) (order : Array UInt32 := #[]) (workers : Nat := 1) : Target :=
  x64Policy (Backend.X64ServingHost.LazyReader.ReadMap C) order workers

/-- **x86-64**, on Zellic's model. `order` is any layout hint and `workers` any number of planner threads. -/
def x64 (order : Array UInt32 := #[]) (workers : Nat := 1) : Target :=
  x64Policy Backend.X64HostOracle.TableOk order workers

/-- **ARMv8-A** under any external-account table policy `policy`, on LNSym's model. -/
def arm64Policy (policy : Backend.X64HostOracle.HostLayout → GuestMem → Prop)
    (order : Array UInt32 := #[]) (workers : Nat := 1) : Target where
  toNative := arm64NativePolicy policy
  compile q := compileFor 1 order q (VerifiedFrontend.plan workers q)
  Fits art := art.code.size ≠ 0
  ends := by
    intro q wf fit s sys hsys host n vm v code m he hm hv
    have A := Arm64TargetCompile.targetAdequate (policy := policy) wf (Arm64Safe.laidIn order wf (VerifiedFrontend.canonical workers wf)) fit
    rcases packedSegmentSim_whole_run (A.sim s host hsys) n vm m (A.accepts s host hsys he hm) hv with ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
      exact .inl ⟨k, m', hk, hs, r1, ⟨r2, r3, r4, fun _ => r5, r6⟩, fun e => by subst e; exact A.final s host hsys hh⟩
    · exact .inr ⟨hc, hn⟩

/-- **ARMv8-A** with lazy-read external account tables (`SkewTableOk C`). -/
def arm64SkewLazy (C : Backend.X64HostOracle.Capacity) (order : Array UInt32 := #[]) (workers : Nat := 1) : Target :=
  arm64Policy (Backend.X64HostOracle.SkewTableOk C) order workers

/-- **ARMv8-A**, on LNSym's model. The compiler gives no image where a branch would not reach. -/
def arm64 (order : Array UInt32 := #[]) (workers : Nat := 1) : Target :=
  arm64Policy Backend.X64HostOracle.TableOk order workers

/-- **RV64IM**, hosted: the image computes and branches, and asks its host for memory, frames and system calls by `ecall`
    (`Rv64.service`). The guest state is the host's, so what the host finds is that state itself. -/
def rv64 : Target where
  toNative := rv64Native
  compile := Rv64.compile
  Fits := Rv64.Fits
  ends := by
    intro q wf fit s sys hsys host n vm v code m he hm hv
    subst hm
    rcases Rv64.packed_rv64_ends wf (Rv64.emit_ne_iff.mpr fit) he hv with ⟨k, ms, hk, hs, ret, R, fin⟩ | h
    · exact .inl ⟨k, ms, hk, hs, ret, R, fun e => ⟨congrArg VmState.mem (fin e), congrArg HostSide.of (fin e)⟩⟩
    · exact .inr h

/-- **What the host has when the image comes back from a run that ended with `code` in `v`.** It is back after some steps and
    reads the results of the run. After `ok` it finds the memory of `v`, accounts included, and with handlers that give no units
    back the return data of `v` is on its side. The other case is a step bound that ran out before the units did. -/
def Native.Ends (T : Native) {s : T.Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (host : T.Host s art ver cfg sys) (m : T.State) (code : ExitCode) (v : VmState) : Prop :=
  (∃ k m', 1 ≤ k ∧ StepN (T.machine host) k m m' ∧ T.Returned s m' ∧
    Reads (T.exit s m') (T.units s m') (T.haltPc s m') (T.r0 s m') code v ∧
    (code = .ok → T.Finds host v.mem m' ∧ (SyscallsMetered sys → T.side m' = .of v))) ∨
  (code = .outOfCompute ∧ ¬ v.cu ≤ 0)

/-! ## 2. Any frontend, any middle end, any target -/

section
variable {P S Fuel Err : Type} (F : VerifiedFrontend P S Fuel Err) (M : Pipeline) (T : Target)
  {p : P} {ir : PackedIrProg} {sys : SyscallHandler} {fuel : Fuel} {x y : S} {code : ExitCode}

/-- The image of a lowered program. -/
def image (ir : PackedIrProg) : CompiledArtifact := T.compile (M.pass.run ir)

/-- **The compiler**: lower, optimize, emit. -/
def compile (src : P) : Except Err CompiledArtifact := (F.lower src).map (image M T)

theorem compile_ok (h : F.lower p = .ok ir) : compile F M T p = .ok (image M T ir) := by rw [compile, h]; rfl

/-- The images are those of `VerifiedFrontend.compileTo`, whatever the layout hint and the number of threads. -/
theorem image_x64 (order : Array UInt32) (workers : Nat) (ir : PackedIrProg) :
    image M (x64 order workers) ir = VerifiedFrontend.nativeImage .x64 M workers order ir := rfl
theorem image_arm64 (order : Array UInt32) (workers : Nat) (ir : PackedIrProg) :
    image M (arm64 order workers) ir = VerifiedFrontend.nativeImage .arm64 M workers order ir := rfl
theorem image_rv64 (order : Array UInt32) (workers : Nat) (ir : PackedIrProg) :
    image M rv64 ir = VerifiedFrontend.nativeImage .rv64 M workers order ir := rfl

/-- **From a source run to the return of the image.** `F` lowers `p`, `M` optimizes, `T` emits. A host that meets the target's
    contract calls the image on the state the source starts in. The image comes back with what the source run computes. -/
theorem ends (h : F.lower p = .ok ir) (fit : T.Fits (image M T ir)) {s : T.Site} (hsys : TargetSyscallWf sys) (ha : F.Allows sys)
    (host : T.Host s (image M T ir) (M.pass.run ir).version (M.pass.run ir).cfg sys) {m : T.State} (hx : F.Starts p x)
    (hm : T.Entered host (F.initial x) m) (hy : F.Halts p sys fuel x code y) : ∃ loc, T.Ends host m code (F.result y loc) := by
  obtain ⟨n, loc, v, hv, obs, side⟩ := F.runs M h hsys ha hx hy
  refine ⟨loc, ?_⟩
  rcases T.ends (F.optimized M h) fit hsys host ((F.entry h hx).transport (M.pass.entryPc_eq ir)) hm hv with
    ⟨k, m', hk, hs, ret, R, fin⟩ | ⟨hc, hn⟩
  · refine .inl ⟨k, m', hk, hs, ret, R.of_obs obs, fun e => ?_⟩
    subst e
    obtain ⟨f1, f2⟩ := fin rfl
    exact ⟨by rw [← obs.2.2.2.1]; exact f1, fun hq => f2.trans (side hq (.inl rfl))⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

end

/-! ## 3. The two frontends there are -/

section
variable (M : Pipeline) (T : Target)

/-- The program a text lowers to. -/
abbrev lifted (X : ExportsProved.Text) : PackedIrProg := liftVerifiedProgramWithRaw X.prog X.text

/-- The middle end keeps the version and the configuration of the text. -/
theorem lifted_header (hM : M.Headed) (X : ExportsProved.Text) :
    (M.pass.run (lifted X)).version = X.ver ∧ (M.pass.run (lifted X)).cfg = X.cfg := by
  obtain ⟨h1, h2, -, -⟩ := verifyProgramWithConfig_raw_operandOk X.ok
  exact ⟨(hM (lifted X)).1.trans h1, (hM (lifted X)).2.1.trans h2⟩

/-- **sBPF.** A text that verifies, any middle end, any target: the image ends as the interpreter does. `art` is the image
    under any name, so that the bytes of an export can stand for it. -/
theorem sbpf_ends (hM : M.Headed) (X : ExportsProved.Text) {art : CompiledArtifact} (hart : image M T (lifted X) = art) (fit : T.Fits art)
    {s : T.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (host : T.Host s art X.ver X.cfg sys)
    {m : T.State} {fuel : Nat} {vm vmF : VmState} {code : ExitCode} (hvm : X.Starts vm) (hm : T.Entered host vm m)
    (hrun : Sbpf.runFuel X.prog sys fuel vm = .halt code vmF) : T.Ends host m code vmF := by
  subst hart
  obtain ⟨hv, hc⟩ := lifted_header M hM X
  revert hm; revert host
  rw [← hv, ← hc]
  intro host hm
  obtain ⟨_, h⟩ := ends sbpfFrontend M T (p := X) (x := vm) (y := vmF) (fuel := fuel) rfl fit hsys trivial host hvm hm hrun
  exact h

/-- **StructuredImp.** A statement that lowers, any middle end, any target: the image ends as the evaluator of the syntax
    does, at some place `loc` of the image's own. -/
theorem structuredImp_ends {p : StructuredImp.Stmt} {ir : PackedIrProg} (h : StructuredImp.lower p = .ok ir)
    (fit : T.Fits (image M T ir)) {s : T.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (ha : StructuredImp.Independent sys)
    (host : T.Host s (image M T ir) (M.pass.run ir).version (M.pass.run ir).cfg sys) {m : T.State} {a b : StructuredImp.State}
    (hx : 11 ≤ a.regs.size) (hm : T.Entered host (a.vm 0) m) {fuel : Nat} {c : ExitCode}
    (run : StructuredImp.eval p (StructuredImp.handler sys) fuel a = .stop c b) : ∃ loc, T.Ends host m c (b.vm loc) :=
  ends StructuredImp.frontend M T (p := p) (x := a) (y := b) (fuel := fuel) h fit hsys ha host hx hm run

end

/-! ## 4. The images the C interface returns -/

/-- With a pipeline for the middle end, the x86-64 image is the one `compileFor` makes, which the C interface returns
    (`ExportsProved.registries_export`). -/
theorem preset_x64 (o : OptPreset) (order : Array UInt32) (workers : Nat) (X : ExportsProved.Text) :
    image (.preset o) (x64 order workers) (lifted X) = compileFor 2 order (X.ir o) (ExportsProved.planFor (X.ir o)) := by
  simp only [image, x64, x64Policy, VerifiedFrontend.plan_eq, ExportsProved.Text.ir, Pipeline.preset]

theorem preset_arm64 (o : OptPreset) (order : Array UInt32) (workers : Nat) (X : ExportsProved.Text) :
    image (.preset o) (arm64 order workers) (lifted X) = compileFor 1 order (X.ir o) (ExportsProved.planFor (X.ir o)) := by
  simp only [image, arm64, arm64Policy, VerifiedFrontend.plan_eq, ExportsProved.Text.ir, Pipeline.preset]

/-! ## 5. A program whose code is replaced while it is in use

`Tiered.tiered_schedule_sound_x64` and `_arm64` give the caller the fields of the context, and on x86-64 ask for the size of every
image. Here the caller also finds the memory and the return data, on both, and the size is what the export itself tested
(`registries_export_x64_size`). -/

/-- **A call of the image `bytes` returns what the interpreter computes**, memory and return data too, on every host that meets
    the target's contract and from every state the program may start in. -/
def Returns (T : Native) (X : ExportsProved.Text) (sys : SyscallHandler) (bytes : ByteArray) (vm : VmState) : Prop :=
  ∃ art : CompiledArtifact, art.code = bytes ∧
    ∀ {s : T.Site} (host : T.Host s art X.ver X.cfg sys) {fuel : Nat} {vmF : VmState} {code : ExitCode} {m : T.State},
      X.Starts vm → T.Entered host vm m → Sbpf.runFuel X.prog sys fuel vm = .halt code vmF → T.Ends host m code vmF

theorem returns_x64 {I : Tiered.Source} {bytes : ByteArray} (h : Tiered.Export I 2 bytes) {X : ExportsProved.Text} (hX : I.Text X)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : Returns x64Native X sys bytes vm := by
  have size : 3 * bytes.size < 2 ^ 31 := by
    obtain ⟨workers, o, order, hOk, rfl⟩ := h
    exact (ExportsProved.registries_export_x64_size hOk).2
  obtain ⟨o, order, rfl, -⟩ := h.image hX
  exact ⟨_, rfl, fun host => fun hvm hm hrun => sbpf_ends (.preset o) (x64 order) (.preset o) X (preset_x64 o order 1 X) size hsys host hvm hm hrun⟩

theorem returns_arm64 {I : Tiered.Source} {bytes : ByteArray} (h : Tiered.Export I 1 bytes) {X : ExportsProved.Text} (hX : I.Text X)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (vm : VmState) : Returns arm64Native X sys bytes vm := by
  obtain ⟨o, order, rfl, size⟩ := h.image hX
  exact ⟨_, rfl, fun host => fun hvm hm hrun => sbpf_ends (.preset o) (arm64 order) (.preset o) X (preset_arm64 o order 1 X) size hsys host hvm hm hrun⟩

/-- **x86-64, whatever the schedule.** `s` is any state that any number of threads reach by calling the handle while versions are
    compiled, dropped, published, closed and unmapped in any order. A call that is inside a compiled version runs mapped code,
    and that code returns what the interpreter computes; so does every call that came back. -/
theorem tiered_x64 {I : Tiered.Source} {X : ExportsProved.Text} (hX : I.Text X) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : Tiered.State (Option ByteArray) VmState} (h : Tiered.Reach (Tiered.Version I 2) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ Returns x64Native X sys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → Returns x64Native X sys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc => ?_, fun vm bytes hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, returns_x64 h3 hX hsys vm⟩
  · exact returns_x64 (h.served hl) hX hsys vm

/-- **ARM64**, the same. -/
theorem tiered_arm64 {I : Tiered.Source} {X : ExportsProved.Text} (hX : I.Text X) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : Tiered.State (Option ByteArray) VmState} (h : Tiered.Reach (Tiered.Version I 1) s) :
    (∀ t vm g bytes, s.who t = .running vm g → (s.gens g).code = some bytes →
      (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧ Returns arm64Native X sys bytes vm) ∧
    (∀ vm bytes, (vm, some (some bytes)) ∈ s.log → Returns arm64Native X sys bytes vm) := by
  refine ⟨fun t vm g bytes ht hc => ?_, fun vm bytes hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    rw [hc] at h3
    exact ⟨h1, h2, returns_arm64 h3 hX hsys vm⟩
  · exact returns_arm64 (h.served hl) hX hsys vm

/-- **x86-64, with the `Lazy` version.** If the version is an image, the call returns what the interpreter computes. If it is
    the `Lazy` one, its blocks are compiled from the same verified text. -/
theorem tiered_with_lazy {I : Tiered.Source} {X : ExportsProved.Text} (hX : I.Text X) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {s : Tiered.State (PackedIrProg ⊕ ByteArray) VmState} (h : Tiered.Reach (Tiered.VersionWithLazy I) s) :
    (∀ t vm g, s.who t = .running vm g → (s.gens g).unmaps = 0 ∧ (s.gens g).due = false ∧
      (∀ bytes, (s.gens g).code = .inr bytes → Returns x64Native X sys bytes vm) ∧
      ∀ ir, (s.gens g).code = .inl ir → X64Lazy.LazyText X ir) ∧
    (∀ vm bytes, (vm, some (.inr bytes)) ∈ s.log → Returns x64Native X sys bytes vm) ∧
    ∀ vm ir, (vm, some (.inl ir)) ∈ s.log → X64Lazy.LazyText X ir := by
  refine ⟨fun t vm g ht => ?_, fun vm bytes hl => ?_, fun vm ir hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.runs_mapped ht
    refine ⟨h1, h2, fun bytes hc => ?_, fun ir hc => ?_⟩ <;> rw [hc] at h3
    · exact returns_x64 h3 hX hsys vm
    · exact h3.lazy_text hX
  · exact returns_x64 (h.served hl) hX hsys vm
  · exact Tiered.VersionWithLazy.lazy_text (h.served hl) hX

/-! ## 6. A relocated ELF

`ffi/lean_svm_jit_cabi.c` compiles an ELF by `trjitt_cabi_compile_elf_preset_workers`, with the pipeline and the number of
threads of the handle. `ExportsProved.elf_export_workers` is about that export. -/

section Elf
open ExportsProved (ElfFits ElfImage elf_export_workers elf_export_workers_x64_size)
open CAbiExports (compileElfCAbiPresetWorkers)

variable {elf : ByteArray} {workers : UInt32} {o : OptPreset}

/-- **x86-64.** The export returned status 0, which it does only for an image it has tested for size
    (`elf_export_workers_x64_size`). Then the bytes are the image of the text the loader relocated, and a call of them returns
    what the interpreter computes on that text. -/
theorem elf_x64 (hfit : ElfFits elf) (hok : (compileElfCAbiPresetWorkers workers o elf 2).1[0]! = 0) :
    ∃ i : ElfImage elf 2, i.ReturnedBy workers o ∧
      ∀ {s : x64Native.Site} {sys : SyscallHandler}, TargetSyscallWf sys → ∀ (host : x64Native.Host s (i.artifact o) i.ver (i.checked hfit).cfg sys)
        {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : x64Native.State}, (i.checked hfit).Starts vm → x64Native.Entered host vm m →
        Sbpf.runFuel i.prog sys fuel vm = .halt code vmF → x64Native.Ends host m code vmF := by
  obtain ⟨i, hi⟩ := elf_export_workers hok
  refine ⟨i, hi, fun hsys host => fun hvm hm hrun => ?_⟩
  have hcode := (elf_export_workers_x64_size hok).2
  rw [hi.1] at hcode
  exact sbpf_ends (.preset o) x64 (.preset o) (i.checked hfit) (preset_x64 o #[] 1 (i.checked hfit)) hcode hsys host hvm hm hrun

/-- **ARM64**, the same. The export gives no bytes where a branch would not reach. -/
theorem elf_arm64 (hfit : ElfFits elf) (hok : (compileElfCAbiPresetWorkers workers o elf 1).1[0]! = 0) :
    ∃ i : ElfImage elf 1, i.ReturnedBy workers o ∧
      ∀ {s : arm64Native.Site} {sys : SyscallHandler}, TargetSyscallWf sys → ∀ (host : arm64Native.Host s (i.artifact o) i.ver (i.checked hfit).cfg sys)
        {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : arm64Native.State}, (i.checked hfit).Starts vm → arm64Native.Entered host vm m →
        Sbpf.runFuel i.prog sys fuel vm = .halt code vmF → arm64Native.Ends host m code vmF := by
  obtain ⟨i, hi⟩ := elf_export_workers hok
  exact ⟨i, hi, fun hsys host => fun hvm hm hrun =>
    sbpf_ends (.preset o) arm64 (.preset o) (i.checked hfit) (preset_arm64 o #[] 1 (i.checked hfit)) hi.2 hsys host hvm hm hrun⟩

end Elf

/-! ## 7. Synthesized code

`AssuranceCapstone.kind_image_x64` and `kind_image_arm64` are one statement here, for any middle end and any target, and the
exported form asks for no size: the export tested it. -/

section Kind
open Trjitt.Decompile.Kind Trjitt.SvmSyscalls Trjitt.AssuranceCapstone Trjitt.CAbiExports

/-- **What a host learns from the return of the image of synthesized code.** The image comes back. If the host reads exit code 0,
    then `z` is what it finds in memory and has for return data, and the journal that is found takes the accounts back. With
    `r0 = 1` the program that the code stands for ends well from `p`, and `z` holds its result, units, return data and accounts. -/
def KindEnds (T : Native) {s : T.Site} {art : CompiledArtifact} {ver : Sbpf.Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (host : T.Host s art ver cfg sys) (m : T.State) (prog : VerifiedProgram) (rest : SyscallHandler) (Y : Lay) (p : VmState) : Prop :=
  ∃ n m', 1 ≤ n ∧ StepN (T.machine host) n m m' ∧ T.Returned s m' ∧
    (T.exit s m' = 0 → ∃ z, T.Finds host z.mem m' ∧ T.side m' = .of z ∧ TakesBack Y p z ∧
      (T.r0 s m' = 1 → Stands prog rest Y p z))

variable {P : Loaded} {L : Lims} {W : Changes} {c : SyscallCfg} {inner : SyscallHandler} {p q : VmState}

/-- **Synthesized code behind any middle end on any target.** `X` is the text of the code. -/
theorem kind_image (M : Pipeline) (hM : M.Headed) (T : Target) (k : KeptKind P L W) {X : ExportsProved.Text} (hX : X.prog = k.synth.code)
    {art : CompiledArtifact} (hart : image M T (lifted X) = art) (fit : T.Fits art)
    (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32)
    (hi : Obeys inner (innerSpec W)) (hw : TargetSyscallWf inner) {s : T.Site}
    (host : T.Host s art X.ver X.cfg (kindSys c inner W k.synth.lay)) {m : T.State}
    (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code k.synth.lay p q)
    (hn : (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62) (hm : T.Entered host q m) :
    KindEnds T.toNative host m P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) k.synth.lay p := by
  obtain ⟨e, z, h, ho, g1, g2⟩ := kind_ends k hg hd hi hp hcu hq hn
  rw [← hX] at h
  rcases sbpf_ends M T hM X hart fit (kindSys_targetWf c hw W k.synth.lay) host (kind_starts hX hq) hm h with
    ⟨n, m', h1, h2, h3, R, fin⟩ | ⟨he, hz⟩
  · refine ⟨n, m', h1, h2, h3, fun h0 => ?_⟩
    have ok := (CpiNative.code_ok R.exit R.abort).mp h0
    obtain ⟨a, b⟩ := fin ok
    exact ⟨z, a, b (metered_units _ _).1, g2, fun hr => g1 ok ((R.r0 ok).symm.trans hr)⟩
  · exact absurd (ho he) hz

/-- What every host that meets the contract learns from the exported bytes of a kind. -/
def KindReturns (T : Native) (P : Loaded) (J : KindJob) (K : Kept P J.changes) (bytes : ByteArray) : Prop :=
  ∃ art : CompiledArtifact, art.code = bytes ∧ ∀ {c : SyscallCfg} {inner : SyscallHandler}, c.vm.enableStackFrameGaps = false →
    (∀ m, (c.crypto.sha256 m).size ≤ 32) → Obeys inner (innerSpec J.changes) → TargetSyscallWf inner → ∀ {s : T.Site}
      (host : T.Host s art P.prog.version (codeConfig P.prog.version) (kindSys c inner J.changes K.kind.synth.lay)) {m : T.State} {p q : VmState},
      Starts P.prog K.lims p → 0 ≤ p.cu.toInt → CodeStarts K.kind.synth.code K.kind.synth.lay p q →
      (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62 → T.Entered host q m →
      KindEnds T host m P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) K.kind.synth.lay p

variable {P : Loaded} {J : KindJob} {K : Kept P J.changes} {workers flags : UInt32} {o : OptPreset} {hint bytes : ByteArray}

/-- **From the runs that were seen to the bytes that run, on x86-64.** `keepKind` made code of some runs, and the C interface
    compiled its text with status 0 to `bytes`. No premise on their size: the export answers an image that is too large with
    a status that is not 0. -/
theorem exported_kind_x64 (h : keepKind P J = .ok K) (small : K.kind.synth.text.size / 8 < 2 ^ 23)
    (hv : Sbpf.Version.ofFlags flags = some P.prog.version)
    (hOk : compileCodeWithConfigCAbiPresetWorkers workers o K.kind.synth.text 0 flags 2 0x100000000 64 32768 0 hint = (0, bytes)) :
    KindReturns x64Native P J K bytes := by
  have size : 3 * bytes.size < 2 ^ 31 := by
    have z := ExportsProved.config_x64_size (congrArg Prod.fst hOk)
    rw [hOk] at z
    exact z.2
  obtain ⟨ver, prog, hv', hp, hb, -⟩ := compileCodeWithConfigCAbiPresetWorkers_image (congrArg Prod.fst hOk)
  obtain rfl : P.prog.version = ver := Option.some.inj (hv.symm.trans hv')
  rw [codeConfig_eq] at hp
  obtain rfl : K.kind.synth.code = prog := Except.ok.inj ((keepKind_verifies h).symm.trans hp)
  replace hb := (congrArg Prod.snd hOk).symm.trans hb
  dsimp only at hb
  subst hb
  exact ⟨_, rfl, fun hg hd hi hw _ host _ _ _ hp hcu hq hn hm =>
    kind_image (.preset o) (.preset o) (x64 (orderOf hint)) K.kind (X := kindText h small) rfl
      (preset_x64 o (orderOf hint) 1 (kindText h small)) size hg hd hi hw host hp hcu hq hn hm⟩

/-- **On ARM64**, the same. -/
theorem exported_kind_arm64 (h : keepKind P J = .ok K) (small : K.kind.synth.text.size / 8 < 2 ^ 23)
    (hv : Sbpf.Version.ofFlags flags = some P.prog.version)
    (hOk : compileCodeWithConfigCAbiPresetWorkers workers o K.kind.synth.text 0 flags 1 0x100000000 64 32768 0 hint = (0, bytes)) :
    KindReturns arm64Native P J K bytes := by
  obtain ⟨ver, prog, hv', hp, hb, hz⟩ := compileCodeWithConfigCAbiPresetWorkers_image (congrArg Prod.fst hOk)
  obtain rfl : P.prog.version = ver := Option.some.inj (hv.symm.trans hv')
  rw [codeConfig_eq] at hp
  obtain rfl : K.kind.synth.code = prog := Except.ok.inj ((keepKind_verifies h).symm.trans hp)
  replace hb := (congrArg Prod.snd hOk).symm.trans hb
  dsimp only at hb
  subst hb
  exact ⟨_, rfl, fun hg hd hi hw _ host _ _ _ hp hcu hq hn hm =>
    kind_image (.preset o) (.preset o) (arm64 (orderOf hint)) K.kind (X := kindText h small) rfl
      (preset_arm64 o (orderOf hint) 1 (kindText h small)) hz hg hd hi hw host hp hcu hq hn hm⟩

end Kind

/-! ## 8. The C kernel and the deployed program

Three results stood apart: the emitted header parses back to the functions it was written from and each computes what its
model does (`C99.token_verified`), the model computes the kernel (`mintToFn_sound`), and where the kernel accepts, the deployed
program run from its entry does what the fast path does (`mintTo_instr`). Here they are one statement, for `MintTo` and `Burn`.
What stays outside: `trjitt_token_mint_to_answer` and `trjitt_token_burn_answer` in `include/trjitt_token.h`, the C written
by hand that reads the fields out of the accounts and calls the kernel. `mintToArgs` and `burnArgs` say what it has to pass. -/

namespace Kernel
open Decompile Decompile.CKernel Decompile.TokenFastPath Decompile.TokenFastPath.Supply
open Sbpf SvmSyscalls Analysis FastLane Layout RoundTrip MainnetBench

/-- The fields of a `MintTo` in the order of the kernel's parameters. -/
def mintToArgs (tx : Tx) (M T A : Pair) (ix : ByteArray) : List CVal :=
  [ .bool (decide (A.1 ∈ tx.signers)), .bool (tx.isWritable M.1), .bool (tx.isWritable T.1),
    .u64 M.2.data.size.toUInt64, .u64 T.2.data.size.toUInt64, .u64 A.2.data.size.toUInt64,
    .u64 (readU64LE M.1 0), .u64 (readU64LE M.1 8), .u64 (readU64LE M.1 16), .u64 (readU64LE M.1 24),
    .u8 (M.2.data.get! 0), .u64 (readU64LE M.2.data 4), .u64 (readU64LE M.2.data 12), .u64 (readU64LE M.2.data 20),
    .u64 (readU64LE M.2.data 28), .u64 (readU64LE M.2.data 36), .u8 (M.2.data.get! 45),
    .u64 (readU64LE T.2.data 0), .u64 (readU64LE T.2.data 8), .u64 (readU64LE T.2.data 16), .u64 (readU64LE T.2.data 24),
    .u8 (T.2.data.get! 108), .u8 (T.2.data.get! 109),
    .u64 (readU64LE A.1 0), .u64 (readU64LE A.1 8), .u64 (readU64LE A.1 16), .u64 (readU64LE A.1 24),
    .u8 (ix.get! 0), .u64 ix.size.toUInt64, .u64 (readU64LE ix 1) ]

/-- The fields of a `Burn`. -/
def burnArgs (tx : Tx) (T M A : Pair) (ix : ByteArray) : List CVal :=
  [ .bool (decide (A.1 ∈ tx.signers)), .bool (tx.isWritable T.1), .bool (tx.isWritable M.1),
    .u64 T.2.data.size.toUInt64, .u64 M.2.data.size.toUInt64, .u64 A.2.data.size.toUInt64,
    .u64 (readU64LE T.2.data 0), .u64 (readU64LE T.2.data 8), .u64 (readU64LE T.2.data 16), .u64 (readU64LE T.2.data 24),
    .u64 (readU64LE T.2.data 32), .u64 (readU64LE T.2.data 40), .u64 (readU64LE T.2.data 48), .u64 (readU64LE T.2.data 56),
    .u64 (readU64LE T.2.data 64), .u64 (readU64LE T.2.data 76), .u8 (T.2.data.get! 72), .u8 (T.2.data.get! 108),
    .u8 (T.2.data.get! 109),
    .u64 (readU64LE M.1 0), .u64 (readU64LE M.1 8), .u64 (readU64LE M.1 16), .u64 (readU64LE M.1 24),
    .u64 (readU64LE M.2.data 36), .u8 (M.2.data.get! 45),
    .u64 (readU64LE A.1 0), .u64 (readU64LE A.1 8), .u64 (readU64LE A.1 16), .u64 (readU64LE A.1 24),
    .u8 (ix.get! 0), .u64 ix.size.toUInt64, .u64 (readU64LE ix 1) ]

variable {tx : Tx} {M T A : Pair} {ix : ByteArray}

/-- The function in the header returns the kernel's answer, with no undefined behaviour on the way. -/
theorem mintTo_header (tx : Tx) (M T A : Pair) (ix : ByteArray) :
    evalC99 [] (C99.target mintToFn) (mintToArgs tx M T A ix) = .ok (.u64 (mintToAnswer tx M T A ix)) := by
  have hs : C99.scope mintToFn = .leaf := by unfold C99.scope; exact ite_eq_left (by decide +kernel)
  obtain ⟨-, hv⟩ := C99.token_verified.2 mintToFn (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨w, hw, hc⟩ := hv (mintToArgs tx M T A ix) ⟨0, by unfold mintToArgs; repeat' constructor⟩
  rw [hs] at hw hc
  change mintToFn.eval [] _ = some w at hw
  unfold mintToArgs at hw
  rw [mintToFn_sound] at hw
  cases hw
  exact hc

theorem burn_header (tx : Tx) (T M A : Pair) (ix : ByteArray) :
    evalC99 [] (C99.target burnFn) (burnArgs tx T M A ix) = .ok (.u64 (burnAnswer tx T M A ix)) := by
  have hs : C99.scope burnFn = .leaf := by unfold C99.scope; exact ite_eq_left (by decide +kernel)
  obtain ⟨-, hv⟩ := C99.token_verified.2 burnFn (.tail _ (.tail _ (.head _)))
  obtain ⟨w, hw, hc⟩ := hv (burnArgs tx T M A ix) ⟨0, by unfold burnArgs; repeat' constructor⟩
  rw [hs] at hw hc
  change burnFn.eval [] _ = some w at hw
  unfold burnArgs at hw
  rw [burnFn_sound] at hw
  cases hw
  exact hc

/-- **MintTo: the function in the emitted header is the deployed program.** The bytes of the header parse to a list that
    holds the function. On the fields of the three accounts it returns a word `v`, and when `v` is not 0 the deployed SPL
    Token program, run on the bank from its entry with any system calls, mints as the fast path does and spends `v` units. -/
theorem mintTo_c_deployed {elf : ByteArray} (c : Cert elf) {env : Env} {P : FastLane.Program} (dep : Deployed c.baseCert env P)
    (R : Real [M, T, A]) (hM : M.2.owner = splTokenProgramId) (hT : T.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64)
    {cu : Int64} {keys : List Pubkey} :
    (∃ ps, parseC99TranslationUnit tokenHeader.emit = some ps ∧ C99.target mintToFn ∈ ps) ∧
    ∃ v : UInt64, evalC99 [] (C99.target mintToFn) (mintToArgs tx M T A ix) = .ok (.u64 v) ∧
      (v ≠ 0 → v.toNat ≤ env.fuel → (v.toNat : Int) ≤ cu.toInt →
        runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [M, T, A] =
          .ok ([(M.1, change M.2 36 (· + readU64LE ix 1)), (T.1, change T.2 64 (· + readU64LE ix 1)), A],
            cu - Int64.ofInt v.toNat)) :=
  ⟨⟨_, C99.token_verified.1, List.mem_map_of_mem (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩,
    mintToAnswer tx M T A ix, mintTo_header tx M T A ix, fun h fuel budget => mintTo_instr c dep R hM hT hi h fuel budget⟩

/-- **Burn**, the same. -/
theorem burn_c_deployed {elf : ByteArray} (c : Cert elf) {env : Env} {P : FastLane.Program} (dep : Deployed c.baseCert env P)
    (R : Real [T, M, A]) (hT : T.2.owner = splTokenProgramId) (hM : M.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64)
    {cu : Int64} {keys : List Pubkey} :
    (∃ ps, parseC99TranslationUnit tokenHeader.emit = some ps ∧ C99.target burnFn ∈ ps) ∧
    ∃ v : UInt64, evalC99 [] (C99.target burnFn) (burnArgs tx T M A ix) = .ok (.u64 v) ∧
      (v ≠ 0 → v.toNat ≤ env.fuel → (v.toNat : Int) ≤ cu.toInt →
        runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [T, M, A] =
          .ok ([(T.1, change T.2 64 (· - readU64LE ix 1)), (M.1, change M.2 36 (· - readU64LE ix 1)), A],
            cu - Int64.ofInt v.toNat)) :=
  ⟨⟨_, C99.token_verified.1, List.mem_map_of_mem (.tail _ (.tail _ (.head _)))⟩,
    burnAnswer tx T M A ix, burn_header tx T M A ix, fun h fuel budget => burn_instr c dep R hT hM hi h fuel budget⟩

#trjitt_verify_axioms mintTo_header
#trjitt_verify_axioms burn_header
#trjitt_verify_axioms mintTo_c_deployed
#trjitt_verify_axioms burn_c_deployed

end Kernel

#trjitt_verify_axioms x64NativePolicy
#trjitt_verify_axioms x64Native
#trjitt_verify_axioms arm64NativePolicy
#trjitt_verify_axioms arm64Native
#trjitt_verify_axioms rv64Native
#trjitt_verify_axioms x64Policy
#trjitt_verify_axioms x64SkewLazy
#trjitt_verify_axioms x64
#trjitt_verify_axioms arm64Policy
#trjitt_verify_axioms arm64SkewLazy
#trjitt_verify_axioms arm64
#trjitt_verify_axioms rv64
#trjitt_verify_axioms ends
#trjitt_verify_axioms sbpf_ends
#trjitt_verify_axioms structuredImp_ends
#trjitt_verify_axioms image_x64
#trjitt_verify_axioms image_arm64
#trjitt_verify_axioms image_rv64
#trjitt_verify_axioms preset_x64
#trjitt_verify_axioms preset_arm64
#trjitt_verify_axioms returns_x64
#trjitt_verify_axioms returns_arm64
#trjitt_verify_axioms tiered_x64
#trjitt_verify_axioms tiered_arm64
#trjitt_verify_axioms tiered_with_lazy
#trjitt_verify_axioms elf_x64
#trjitt_verify_axioms elf_arm64
#trjitt_verify_axioms kind_image
#trjitt_verify_axioms exported_kind_x64
#trjitt_verify_axioms exported_kind_arm64

end Trjitt.Unified
