-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Rv64Target
import Trjitt.SkewSpan

/-!
# From source execution to a native return

A language supplies its own states, clock, termination relation and compilation errors.
Only the entry and the observable result cross the ABI. A language with no source
instruction pointers can leave the halt location to the lowering proof.

The compiler needs a forward simulation for terminating runs. The packed clock can
differ from the source clock. Both lockstep simulations and skew spans with terminal
observations imply this contract. Return data needs a separate law since
`OutcomeObsEq` does not mention it.
-/

set_option autoImplicit false

namespace Trjitt

open Sbpf Ir Backend Backend.TargetCfgSim
open Backend.X64HostOracle (HostSide)
open ExportsProved (Reads)
open EndToEnd (VmExitObsEq)

namespace VerifiedFrontend

/-- The packed execution that realizes a source result. -/
def Realizes (ir : PackedIrProg) (sys : SyscallHandler) (vm : VmState)
    (code : ExitCode) (result : Nat → VmState) : Prop :=
  ∃ n loc v, packedSemantics.runFuel ir sys n vm = .halt code v ∧
    VmExitObsEq code v (result loc) ∧
    (SyscallsMetered sys → ReturnData.Asked code → HostSide.of v = .of (result loc))

variable {ir : PackedIrProg} {sys : SyscallHandler} {vm : VmState} {code : ExitCode}
  {result : Nat → VmState}

/-- Lockstep at the source fuel, with a separate proof for host-side data. -/
theorem Realizes.lockstep {fuel loc : Nat}
    (h : OutcomeObsEq (packedSemantics.runFuel ir sys fuel vm) (.halt code (result loc)))
    (side : ∀ v, packedSemantics.runFuel ir sys fuel vm = .halt code v →
      SyscallsMetered sys → ReturnData.Asked code → HostSide.of v = .of (result loc)) :
    Realizes ir sys vm code result := by
  cases e : packedSemantics.runFuel ir sys fuel vm with
  | cont _ => rw [e] at h; exact h.elim
  | halt c v =>
    rw [e] at h
    obtain ⟨rfl, obs⟩ := h
    exact ⟨fuel, loc, v, e, obs, side v e⟩

theorem Realizes.exactRun {fuel loc : Nat}
    (e : packedSemantics.runFuel ir sys fuel vm = .halt code (result loc)) :
    Realizes ir sys vm code result := by
  refine .lockstep (OutcomeObsEq.of_eq e) ?_
  intro v hv _ _
  cases hv.symm.trans e
  rfl

section Skew
open SkewSpan

/-- The big-step computation for a packed program. From the entry (`none`),
a nonidentity run must present an actual execution to the indicated halt. -/
def packedRuns (p : PackedIrProg) (handler : SyscallHandler) (start : VmState) : Comp where
  State := Option (ExitCode × VmState)
  Run x y := PLift (x = y ∨ (x = none ∧ ∃ n c v, y = some (c, v) ∧
    packedSemantics.runFuel p handler n start = .halt c v))
  stay _ := ⟨.inl rfl⟩
  seq := by
    intro x y z f g
    refine ⟨?_⟩
    rcases f.down with rfl | ⟨hx, n, c, v, rfl, h⟩
    · exact g.down
    · rcases g.down with rfl | ⟨e, _⟩
      · exact .inr ⟨hx, n, c, v, rfl, h⟩
      · cases e
  stay_seq _ := Subsingleton.elim _ _
  seq_stay _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-- Transport a source run across a skew span. Its upper leg may advance
further under `silent`. At a terminal source state such advances must still
report the same result. The lower leg supplies the packed fuel and run. -/
theorem Realizes.of_skew {A : Comp} (I : Skew A (packedRuns ir sys vm))
    {silent : Test A} (sim : I.Realizes silent) (o : I.ObservePt)
    (start : I.down.at_ (I.observeAt o) = none)
    {z : A.State} (run : A.Run (I.up.at_ (I.observeAt o)) z)
    (terminal : ∀ (r : I.RealizePt) (k : A.Run z (I.up.at_ (I.realizeAt r))), silent k →
      ∃ loc v, I.down.at_ (I.realizeAt r) = some (code, v) ∧ VmExitObsEq code v (result loc) ∧
        (SyscallsMetered sys → ReturnData.Asked code → HostSide.of v = .of (result loc))) :
    Realizes ir sys vm code result := by
  obtain ⟨r, g, k, hk, -⟩ := sim o run
  obtain ⟨loc, v, stop, obs, side⟩ := terminal r k hk
  have d := I.down.run g
  rw [start, stop] at d
  rcases d.down with e | ⟨-, n, c, w, e, h⟩
  · cases e
  · cases e
    exact ⟨n, loc, v, h, obs, side⟩

end Skew
end VerifiedFrontend

/-- A partial compiler with a total correctness obligation on each successful
lowering and terminating source execution. `Fuel` may also index derivations
of a relational semantics. The extra argument of `result` is a halt location. -/
structure VerifiedFrontend (SrcProg SrcState Fuel Err : Type) where
  lower : SrcProg → Except Err PackedIrProg
  initial : SrcState → VmState
  result : SrcState → Nat → VmState
  Starts : SrcProg → SrcState → Prop
  Allows : SyscallHandler → Prop
  Halts : SrcProg → SyscallHandler → Fuel → SrcState → ExitCode → SrcState → Prop
  wf : ∀ {p ir}, lower p = .ok ir → TargetIrWf ir ∧ Fresh ir
  entry : ∀ {p ir x}, lower p = .ok ir → Starts p x → EntryState ir (initial x)
  simulate : ∀ {p ir sys fuel x code y}, lower p = .ok ir → TargetSyscallWf sys →
    Allows sys → Starts p x → Halts p sys fuel x code y →
    VerifiedFrontend.Realizes ir sys (initial x) code (result y)

namespace VerifiedFrontend

variable {P S Fuel Err : Type} (F : VerifiedFrontend P S Fuel Err)
  {p : P} {ir : PackedIrProg} {sys : SyscallHandler} {fuel : Fuel} {x y : S} {code : ExitCode}

/-- Packed execution equivalence alone does not justify native emission.
Bundle a pass with the stronger guarantee its backend consumers require. -/
structure Pipeline where
  pass : VerifiedPackedPass packedSemantics.runFuel
  wf : ∀ i, TargetIrWf i → Fresh i → TargetIrWf (pass.run i)

namespace Pipeline

def identity : Pipeline := ⟨.id _, fun _ h _ => h⟩

def preset (o : OptPreset) : Pipeline := ⟨o.pass, optPreset_targetIrWf o⟩
instance : Coe OptPreset Pipeline := ⟨preset⟩
abbrev quick := preset .quick
abbrev full := preset .full

/-- Add a transformation before fusion. -/
def prepend (tail : Pipeline) (p : VerifiedPackedPass packedSemantics.runFuel)
    (pres : ∀ i, TargetIrWf i → Fresh i → TargetIrWf (p.run i) ∧ Fresh (p.run i)) : Pipeline :=
  ⟨p.compose tail.pass, fun i h f => (pres i h f).elim (tail.wf _)⟩

/-- A post-pass must also handle the fused tails left by the pipeline. -/
def append (head : Pipeline) (p : VerifiedPackedPass packedSemantics.runFuel)
    (pres : ∀ i, TargetIrWf i → TargetIrWf (p.run i)) : Pipeline :=
  ⟨head.pass.compose p, fun i h f => pres _ (head.wf i h f)⟩

end Pipeline

/-- Plan construction is parallel. The planner's result is independent of the worker count. -/
def plan (workers : Nat) (i : PackedIrProg) : MachPlan :=
  buildMachPlanWithWorkers workers i (FastFrontend.buildBlockBoundsCfg i)

theorem plan_eq (workers : Nat) (i : PackedIrProg) : plan workers i = ExportsProved.planFor i :=
  buildMachPlanWithWorkers_eq _ _ _

/-- Use the production architecture selector, including the ARM branch-range check. -/
def image (arch : UInt32) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (i : PackedIrProg) : CompiledArtifact :=
  let q := o.pass.run i
  compileFor arch order q (plan workers q)

def compile (arch : UInt32) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (src : P) : Except Err CompiledArtifact :=
  (F.lower src).map (image arch o workers order)

theorem compile_ok (arch : UInt32) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (h : F.lower p = .ok ir) :
    F.compile arch o workers order p = .ok (image arch o workers order ir) := by
  rw [compile, h]; rfl

/-- Bytes-only API. Pass the hint to the parallel planner directly and let
the x86 emitter consume the block stream without storing a second plan. -/
def compileBytes (arch : UInt32) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (src : P) : Except Err ByteArray := do
  let q := o.pass.run (← F.lower src)
  let cfg := { FastFrontend.buildBlockBoundsCfg q with rpoOrder := order }
  if arch == 2 then return x64Bytes workers q cfg
  if arch == 1 then
    return Arm64TargetCompile.targetBytes q (buildMachPlanWithWorkers workers q cfg)
  return ByteArray.empty

/-- The fast path returns precisely the bytes of the verified artifact. -/
theorem compileBytes_ok (arch : UInt32) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (h : F.lower p = .ok ir) :
    F.compileBytes arch o workers order p = .ok (image arch o workers order ir).code := by
  simp only [compileBytes, h, image, plan_eq, buildMachPlanWithWorkers_eq, x64Bytes_eq]
  show (if arch == 2 then _ else if arch == 1 then _ else _) = _
  split
  · rename_i e
    obtain rfl : arch = 2 := by simpa using e
    exact congrArg Except.ok (code_x64 order (o.pass.run ir)).symm
  split
  · rename_i e
    obtain rfl : arch = 1 := by simpa using e
    exact congrArg Except.ok (code_arm64 order (o.pass.run ir)).symm
  · rename_i h2 h1
    unfold compileFor
    rw [ite_eq_right h1, ite_eq_right h2]
    rfl

theorem optimized (o : Pipeline) (h : F.lower p = .ok ir) : TargetIrWf (o.pass.run ir) :=
  o.wf ir (F.wf h).1 (F.wf h).2

theorem canonical (workers : Nat) {i : PackedIrProg} (h : TargetIrWf i) :
    CanonicalPlanWf packedSemantics i (plan workers i) := by
  rw [plan_eq]
  exact buildMachPlan_canonicalWf i h.toPackedIrWf h.numSlots_lt

theorem runs (o : Pipeline) (h : F.lower p = .ok ir) (hsys : TargetSyscallWf sys)
    (ha : F.Allows sys) (hx : F.Starts p x) (hy : F.Halts p sys fuel x code y) :
    Realizes (o.pass.run ir) sys (F.initial x) code (F.result y) := by
  obtain ⟨n, loc, w, hw, obs, side⟩ := F.simulate h hsys ha hx hy
  have E := fun s hs => o.pass.sound ir s hs n (F.initial x) (F.entry h hx)
  have eq := (E sys hsys.pcWf).trans (OutcomeObsEq.trans (OutcomeObsEq.of_eq hw)
    (show OutcomeObsEq (.halt code w) (.halt code (F.result y loc)) from ⟨rfl, obs⟩))
  exact .lockstep eq fun _ hv hq hk =>
    (HostSide.of_eq (ReturnData.same_side E hsys.pcWf hq hk hv hw)).trans (side hq hk)


/-- Any verified target, including targets parameterized by a layout policy.
The second alternative is the packed runner's artificial step cutoff. -/
theorem compile_to_target_sound {Arch M : Type} (vt : VerifiedTarget Arch M packedSemantics)
    (o : Pipeline) (workers : Nat) (h : F.lower p = .ok ir) {s : Arch}
    (fit : vt.codeFits s (vt.compile s (o.pass.run ir) (plan workers (o.pass.run ir))))
    (hsys : TargetSyscallWf sys) (ha : F.Allows sys)
    (host : vt.Host s (vt.compile s (o.pass.run ir) (plan workers (o.pass.run ir)))
      (o.pass.run ir).version (o.pass.run ir).cfg sys)
    {m : M} (hx : F.Starts p x) (hm : vt.adequacy.abiEntryRel host (F.initial x) m)
    (hy : F.Halts p sys fuel x code y) :
    ∃ loc, (∃ k m', 1 ≤ k ∧ StepN (vt.hostMachine host) k m m' ∧
      vt.adequacy.atCleanReturn s m' ∧
      Reads (vt.adequacy.readExitCode s m') (vt.adequacy.readRemCu s m')
        (vt.adequacy.readHaltPc s m') (vt.adequacy.readRetR0 s m') code (F.result y loc)) ∨
      (code = .outOfCompute ∧ ¬ (F.result y loc).cu ≤ 0) := by
  obtain ⟨n, loc, v, hv, obs, -⟩ := F.runs o h hsys ha hx hy
  have wf := F.optimized o h
  have hp := canonical workers wf
  have e := vt.adequacy.sim_accepts_abi_entry s _ _ sys host wf hp hsys fit _ _
    ((F.entry h hx).transport (o.pass.entryPc_eq ir)) hm
  refine ⟨loc, ?_⟩
  rcases verifiedTarget_whole_run s _ _ sys host wf hp hsys fit n _ m e hv with
    ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
      vt.adequacy.sim_observes_halt s _ _ sys host wf hp hsys fit _ _ _ hh
    exact .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

open X64AdequacyBundle (Site HostedState Host)
open Arm64AdequacyBundle (Arm64Site ArmHostedState Arm64Host)

/-- Native steps, the context fields, caller-visible memory and return data. -/
def X64Ends (ir : PackedIrProg) (start : VmState) {s : Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig}
    (host : Host s art ver cfg sys) (m : HostedState) (c : ExitCode) (v : VmState) : Prop :=
  (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
    Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1)
      (X64Adequacy.readHaltPc s.abi m'.1.1) (X64Adequacy.readRetR0 s.abi m'.1.1) c v ∧
    (c = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi v.mem m'.1.1 ∧ m'.2 = .of v) ∧
    (c = .outOfCompute → SyscallsMetered sys →
      m'.2 = .of v ∨ ∃ n w, packedSemantics.runFuel ir sys n start = .halt .outOfCompute w ∧
        HostSide.of w = .of v ∧ X64Safe.CallTrace host.machine ir sys start m m' w)) ∨
  (c = .outOfCompute ∧ ¬ v.cu ≤ 0)

def Arm64Ends {s : Arm64Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig}
    (host : Arm64Host s art ver cfg sys) (m : ArmHostedState) (c : ExitCode) (v : VmState) : Prop :=
  (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
    Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m')
      (Arm64AdequacyBundle.readHaltPc s m') (Arm64AdequacyBundle.readRetR0 s m') c v ∧
    (c = .ok → SyscallsMetered sys →
      Arm64ProgramSim.HostReads host.env v.mem m'.1 ∧ m'.2 = .of v)) ∨
  (c = .outOfCompute ∧ ¬ v.cu ≤ 0)

/-- Zellic x86-64, for every pipeline, every worker count and every block order. -/
theorem compile_to_x64_ends (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (h : F.lower p = .ok ir) (fit : 3 * (image 2 o workers order ir).code.size < 2 ^ 31)
    {s : Site} (hsys : TargetSyscallWf sys) (ha : F.Allows sys)
    (host : Host s (image 2 o workers order ir) (o.pass.run ir).version (o.pass.run ir).cfg sys)
    {m : HostedState} (hx : F.Starts p x) (hm : X64AdequacyBundle.Entered host (F.initial x) m)
    (hy : F.Halts p sys fuel x code y) :
    ∃ loc, X64Ends (o.pass.run ir) (F.initial x) host m code (F.result y loc) := by
  have wf := F.optimized o h
  have A := X64Safe.safeImage order wf (canonical workers wf) fit
  obtain ⟨n, loc, v, hv, obs, side⟩ := F.runs o h hsys ha hx hy
  have e := A.accepts s host hsys ((F.entry h hx).transport (o.pass.entryPc_eq ir)) hm
  refine ⟨loc, ?_⟩
  rcases A.run s host hsys e hv with
    ⟨k, m', hk, hs, hh, calls⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
    refine .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs,
      fun eq hq => ?_, fun eq hq => ?_⟩
    · subst code
      obtain ⟨f1, f2⟩ := A.final s host hsys hh
      exact ⟨by rw [← obs.2.2.2.1]; exact f1, f2.trans (side hq (.inl rfl))⟩
    · subst code
      have same := side hq (.inr rfl)
      exact (calls rfl).imp (fun a => a.trans same) (fun trace => ⟨n, v, hv, same, trace⟩)
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- LNSym ARMv8-A. A nonempty image passed the emitter's reach check. -/
theorem compile_to_arm64_ends (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (h : F.lower p = .ok ir) (fit : (image 1 o workers order ir).code.size ≠ 0)
    {s : Arm64Site} (hsys : TargetSyscallWf sys) (ha : F.Allows sys)
    (host : Arm64Host s (image 1 o workers order ir) (o.pass.run ir).version (o.pass.run ir).cfg sys)
    {m : ArmHostedState} (hx : F.Starts p x) (hm : Arm64AdequacyBundle.Entered host (F.initial x) m)
    (hy : F.Halts p sys fuel x code y) :
    ∃ loc, Arm64Ends host m code (F.result y loc) := by
  have wf := F.optimized o h
  have A := Arm64TargetCompile.targetAdequate wf (Arm64Safe.laidIn order wf (canonical workers wf)) fit
  obtain ⟨n, loc, v, hv, obs, side⟩ := F.runs o h hsys ha hx hy
  have e := A.accepts s host hsys ((F.entry h hx).transport (o.pass.entryPc_eq ir)) hm
  refine ⟨loc, ?_⟩
  rcases packedSegmentSim_whole_run (A.sim s host hsys) n _ m e hv with
    ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := A.observes s host hsys hh
    refine .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, fun _ => r5, r6⟩ obs,
      fun eq hq => ?_⟩
    subst code
    obtain ⟨f1, f2⟩ := A.final s host hsys hh
    exact ⟨by rw [← obs.2.2.2.1]; exact f1, f2.trans (side hq (.inl rfl))⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- Typed CPU selection is separate from the two production C ABI tags.
RV64 emits its own fixed layout and uses no parallel block planner. -/
inductive Cpu where
  | x64 | arm64 | rv64
  deriving Repr, BEq

def nativeImage (cpu : Cpu) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (i : PackedIrProg) : CompiledArtifact :=
  match cpu with
  | .x64 => image 2 o workers order i
  | .arm64 => image 1 o workers order i
  | .rv64 => Rv64.compile (o.pass.run i)

def compileTo (cpu : Cpu) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (src : P) : Except Err CompiledArtifact :=
  (F.lower src).map (nativeImage cpu o workers order)

theorem compileTo_ok (cpu : Cpu) (o : Pipeline) (workers : Nat) (order : Array UInt32)
    (h : F.lower p = .ok ir) :
    F.compileTo cpu o workers order p = .ok (nativeImage cpu o workers order ir) := by
  rw [compileTo, h]; rfl

abbrev compileToX64 (o : Pipeline) (workers : Nat) (order : Array UInt32) :=
  F.compileTo .x64 o workers order
abbrev compileToArm64 (o : Pipeline) (workers : Nat) (order : Array UInt32) :=
  F.compileTo .arm64 o workers order
abbrev compileToRv64 (o : Pipeline) := F.compileTo .rv64 o 1 #[]

theorem compileToRv64_ok (o : Pipeline) (h : F.lower p = .ok ir) :
    F.compileToRv64 o p = .ok (Rv64.target.compile .fixed (o.pass.run ir)
      (plan 1 (o.pass.run ir))) :=
  F.compileTo_ok .rv64 o 1 #[] h

abbrev compileToX64_ends := @compile_to_x64_ends
abbrev compileToArm64_ends := @compile_to_arm64_ends

def Rv64Ends (i : PackedIrProg) (sys : SyscallHandler) (vm : VmState)
    (c : ExitCode) (v : VmState) : Prop :=
  (∃ k m, 1 ≤ k ∧ StepN (Rv64.machine (Rv64.runtime i sys)) k
      (Rv64.start (Rv64.compile i) vm) m ∧ Rv64.atCleanReturn m ∧
    Reads (Rv64.readExitCode m) (Rv64.readRemCu m) (Rv64.readHaltPc m) (Rv64.readRetR0 m) c v ∧
    (c = .ok → m.host.vm.mem = v.mem ∧
      (SyscallsMetered sys → HostSide.of m.host.vm = .of v))) ∨
    (c = .outOfCompute ∧ ¬ v.cu ≤ 0)

/-- The checked RV64 image runs from the concrete entry state on the
byte-fetching machine with the backend's private ECALL environment. -/
theorem compileToRv64_ends (o : Pipeline) (h : F.lower p = .ok ir)
    (fit : (Rv64.emit (o.pass.run ir)).size ≠ 0)
    (hsys : TargetSyscallWf sys) (ha : F.Allows sys) (hx : F.Starts p x)
    (hy : F.Halts p sys fuel x code y) :
    ∃ loc, Rv64Ends (o.pass.run ir) sys (F.initial x) code (F.result y loc) := by
  obtain ⟨n, loc, v, hv, obs, side⟩ := F.runs o h hsys ha hx hy
  refine ⟨loc, ?_⟩
  rcases Rv64.packed_rv64_ends (F.optimized o h) fit
      ((F.entry h hx).transport (o.pass.entryPc_eq ir)) hv with
    ⟨k, m, hk, hs, clean, reads, final⟩ | ⟨hc, hn⟩
  · refine .inl ⟨k, m, hk, hs, clean, reads.of_obs obs, fun ok => ?_⟩
    rw [final ok]
    exact ⟨obs.2.2.2.1, fun hq => side hq (.inl ok)⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

abbrev compile_to_rv64_ends := @compileToRv64_ends

#trjitt_verify_axioms compileTo_ok
#trjitt_verify_axioms compileToRv64_ok
#trjitt_verify_axioms compileToRv64_ends
#trjitt_verify_axioms Realizes.lockstep
#trjitt_verify_axioms Realizes.of_skew
#trjitt_verify_axioms compile_ok
#trjitt_verify_axioms compileBytes_ok
#trjitt_verify_axioms runs
#trjitt_verify_axioms compile_to_target_sound
#trjitt_verify_axioms compile_to_x64_ends
#trjitt_verify_axioms compile_to_arm64_ends

end VerifiedFrontend

/-- The verified text accepted by the C interface, with its original execution clock. -/
def sbpfFrontend : VerifiedFrontend ExportsProved.Text VmState Nat Empty where
  lower T := .ok (liftVerifiedProgramWithRaw T.prog T.text)
  initial := id
  result v _ := v
  Starts T := T.Starts
  Allows _ := True
  Halts T sys n v c w := Sbpf.runFuel T.prog sys n v = .halt c w
  wf := by
    intro T ir h
    cases h
    exact ⟨verifyProgramWithConfig_targetIrWf _ _ _ _ T.hcfg _ T.ok T.small,
      fresh_lifted T.prog T.text⟩
  entry := by
    intro T ir v h hv
    cases h
    exact ⟨hv.regs, hv.pc, hv.frames⟩
  simulate := by
    intro T ir sys n v c w h _ _ _ e
    cases h
    exact VerifiedFrontend.Realizes.exactRun (loc := w.pc)
      ((verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok
        (by have := T.small; omega) sys n v).trans e)

theorem sbpfFrontend_compile (T : ExportsProved.Text) (o : OptPreset)
    (arch : UInt32) (workers : Nat) (order : Array UInt32) :
    sbpfFrontend.compile arch o workers order T =
      .ok (compileFor arch order (T.ir o) (ExportsProved.planFor (T.ir o))) := by
  rw [sbpfFrontend.compile_ok _ _ _ _ (ir := liftVerifiedProgramWithRaw T.prog T.text) rfl]
  simp only [VerifiedFrontend.image, VerifiedFrontend.plan_eq, VerifiedFrontend.Pipeline.preset,
    ExportsProved.Text.ir]

#trjitt_verify_axioms sbpfFrontend
#trjitt_verify_axioms sbpfFrontend_compile

end Trjitt
