import Trjitt.Backend.Arm64EmptyEntry
import Trjitt.Backend.Arm64LiftedRun
import Trjitt.Backend.Arm64ProgramMem
import Trjitt.Backend.X64AdequacyBundle

/-!
# What the C caller of a compiled ARM64 image can rely on

The fields of `TargetAdequacyBundle`, for one program: a host exists, the C caller can enter on every start state, the simulation accepts
that entry, every state of the simulation has the image loaded, and every halt shows the caller the guest's result (`AdequateFor`).
`adequateFor` is the bundle of a covered program, `emptyAdequate` that of a program entered at an empty slot, and `lifted_adequate` that of
every verified program without the optimizer, of every version.

An `Arm64Site` is a placement, because `VerifiedTarget` reads the exit code and the meter through its `Arch`.
-/

namespace Trjitt.Backend.Arm64AdequacyBundle

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Cold (cold_served InText)
open Trjitt.Backend.Arm64ProgramWitness (compiled_image lifted_covered arm64FitsB lifted_fits)
open Trjitt.Backend.Arm64Call (AbiCall)
open Trjitt.Backend.X64ProgramWitness (lifted_frameSafe)
open Trjitt.Backend.X64HostOracle (HostSide)
open Trjitt.Backend.X64ProgramSim (StackOk)
open Trjitt.Backend.X64AdequacyBundle (stackOk_canonical)
open Trjitt.Backend.X64PlannerCover (planOf lifted_plain)

set_option autoImplicit false

/-! ## 1. Placements and hosts -/

/-- Where the image and the context are, the base of the image's native frame, and where the caller goes on. -/
structure Arm64Site where
  base : BitVec 64
  ctx  : BitVec 64
  fb   : BitVec 64
  ra   : BitVec 64

/-- The placement of `callState`, with a native stack for the deepest call chain a configuration can allow. -/
structure Arm64SiteWf (s : Arm64Site) : Prop where
  base : s.base = codeAt
  ctx  : s.ctx = ctxAt
  fb   : s.fb = frameBase (2 ^ 31 - 1)

theorem siteWf_inhabited (ra : BitVec 64) : Arm64SiteWf ⟨codeAt, ctxAt, frameBase (2 ^ 31 - 1), ra⟩ := ⟨rfl, rfl, rfl⟩

/-- **A host** for the image `art` of a version `ver` program compiled for `cfg`: what its callbacks do, and that the placement has room. -/
structure Arm64Host (s : Arm64Site) (art : CompiledArtifact) (ver : Version) (cfg : AgaveConfig) (sys : SyscallHandler) where
  env    : HostEnv
  call   : HostCallContract ver env sys
  serves : ServesFaults call
  wf     : EnvWf env
  ctx    : env.ctx = s.ctx
  img    : ImageAt env s.base art.code
  room   : s.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len
  /-- The native stack holds the deepest call chain. -/
  deep   : env.stack.base.toNat + 192 + 80 * cfg.maxCallDepth ≤ s.fb.toNat
  place  : s.base ≠ 0#64 ∧ s.base.toNat + 2 ^ 32 ≤ 2 ^ 64

abbrev ArmHostedState := ArmState × HostSide

section
variable {s : Arm64Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}

abbrev Arm64Host.machine (h : Arm64Host s art ver cfg sys) : HostMachine ArmHostedState := oracleMachine h.call

/-- The image is where the placement has it. -/
def codeLoaded (s : Arm64Site) (m : ArmHostedState) (art : CompiledArtifact) : Prop := CodeBuf.LoadedArm64 m.1 s.base art.code

/-- **Every branch of the image reaches its target.** An image below 1 MiB always fits, and so does a larger one whose branches were not
    truncated. -/
def codeFits (_ : Arm64Site) (art : CompiledArtifact) : Prop :=
  art.code.size < 2 ^ 31 ∧ (art.code.size < 2 ^ 20 ∨ ∀ ir plan, compileArm64 ir plan = art → outputB ir plan = true)

theorem codeFits_of_small (s : Arm64Site) (art : CompiledArtifact) (h : art.code.size < 2 ^ 20) : codeFits s art :=
  ⟨Nat.lt_trans h (by decide), .inl h⟩

/-- **The C caller has just called the image** on guest state `vm`. -/
structure Entered (h : Arm64Host s art ver cfg sys) (vm : VmState) (m : ArmHostedState) : Prop where
  call  : AbiCall ver h.env s.fb s.ra vm m.1
  at'   : AtWord s.base art.code 0 m.1
  side  : m.2 = .of vm
  /-- Where the version fixes the frames, the guest stack covers those configured, from the frame `r10` points to. -/
  stack : ver.manualStackFrameBump = false → StackOk ver cfg vm

end

/-- The host is back behind the call, with the caller's stack pointer. -/
def atCleanReturn (s : Arm64Site) (m : ArmHostedState) : Prop :=
  r .ERR m.1 = .None ∧ r .PC m.1 = s.ra ∧ r (.GPR 31#5) m.1 = s.fb + 192#64

def readExitCode (s : Arm64Site) (m : ArmHostedState) : UInt32 := .ofBitVec (read_mem_bytes 4 (s.ctx + 96#64) m.1)
def readRemCu (s : Arm64Site) (m : ArmHostedState) : Int64 := .ofBitVec (read_mem_bytes 8 (s.ctx + 88#64) m.1)
def readHaltPc (s : Arm64Site) (m : ArmHostedState) : UInt64 := .ofBitVec (read_mem_bytes 8 (s.ctx + 192#64) m.1)
def readRetR0 (s : Arm64Site) (m : ArmHostedState) : UInt64 := .ofBitVec (read_mem_bytes 8 s.ctx m.1)

/-! ## 2. The image stays loaded -/

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- What the C caller reads of a halt, and after `ok` of the guest's memory and return data, if no syscall halts with `ok`. -/
def Shown (env : HostEnv) (sys : SyscallHandler) (sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (m : ArmHostedState) : Prop :=
  Observed env.ctx sp ra code vm m.1 ∧ (code = .ok → SyscallsNotOk sys → HostReads env vm.mem m.1 ∧ m.2 = .of vm)

theorem ends_shown : Ends (Shown env sys sp ra) ir plan env sys base sp ra fb where
  observed := fun h => h.1
  failed := fun hc ho => ⟨ho, fun e => absurd e hc⟩
  other := fun hs hz hx ho => ⟨ho, fun _ hsys => by
    obtain ⟨h1, -, h2⟩ := stepPackedIr_ok hsys hz hs
    exact absurd (hx h2) (by omega)⟩
  exit := fun hwf hm kept ho => ⟨ho, fun _ _ => ⟨hostReads_of_mapped hwf hm.mapped hm.fixed kept, rfl⟩⟩

/-- The simulation relation, at states with the image loaded. -/
def Linked (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (st : PackedIrState) (m : ArmHostedState) : Prop :=
  Rel (Shown env sys sp ra) ir plan H base sp ra fb (InText ir plan env base sp ra fb) st m ∧ CodeBuf.LoadedArm64 m.1 base (image ir plan)

/-- The image is loaded at every state of the relation, or the host is on its way to the guest's halt. -/
theorem _root_.Trjitt.Backend.Arm64ProgramSim.Rel.loaded {st : PackedIrState} {m : ArmHostedState} (h : Rel (Shown env sys sp ra) ir plan H base sp ra fb (InText ir plan env base sp ra fb) st m) :
    CodeBuf.LoadedArm64 m.1 base (image ir plan) ∨ ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ Shown env sys sp ra code vm t := by
  induction h with
  | start vm hst he hz hg hF hsp hat C => exact .inl hat.1
  | block i G h => exact .inl h.live.at'.1
  | slot isl i t si u G h => exact .inl h.live.at'.1
  | edge isl i t G h => exact .inl h.live.at'.1
  | ahead c st' T _ ih => exact ih.imp_right fun ⟨code, vm, hd, r⟩ => ⟨code, vm, .later T hd, r⟩
  | text G h =>
    obtain ⟨_, _, _, _, _, _, _, _, -, ⟨_, on, -⟩, -⟩ := h.at'
    exact .inl on.at'.1
  | broke code vm hd k t hk run ho => exact .inr ⟨code, vm, hd, k, t, hk, run, ho⟩

/-- One guest step matched by the host, with the image loaded behind the match. A host on its way to the guest's halt waits. -/
theorem linked_match (X : Setting ir plan H base fb) (hcold : ColdTo (Shown env sys sp ra) ir plan H base sp ra fb (InText ir plan env base sp ra fb)) {st : PackedIrState} {m : ArmHostedState}
    (h : Linked ir plan H base sp ra fb st m) :
    (∃ c st' k m', Took ir sys c st st' ∧ StepN (oracleMachine H) k m m' ∧ Linked ir plan H base sp ra fb st' m') ∨
    ∃ code vm' k m', X64ColdMacro.HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ Shown env sys sp ra code vm' m' := by
  obtain ⟨h, hl⟩ := h
  rcases rel_moves X ends_shown hcold h with ⟨c, st', k, m', took, run, R⟩ | hh
  · rcases R.loaded with hl' | ⟨code, vm, hd, k', t, hk, run', ho⟩
    · exact .inl ⟨c, st', k, m', took, run, R, hl'⟩
    · exact .inl ⟨c, st', 0, m, took, .zero _, .broke code vm hd (k + k') t (by omega) (run.trans run') ho, hl⟩
  · exact .inr hh

end

/-- A simulation, from a relation that matches every guest step. -/
def simOf {ir : PackedIrProg} {sys : SyscallHandler} {M : HostMachine ArmHostedState} (E : PackedIrState → ArmHostedState → Prop) (O : ExitCode → VmState → ArmHostedState → Prop)
    (go : ∀ {st m}, E st m → (∃ c st' k m', Took ir sys c st st' ∧ StepN M k m m' ∧ E st' m') ∨
      ∃ code vm' k m', X64ColdMacro.HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN M k m m' ∧ O code vm' m') : PackedSegmentSimSpec M packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := E
  haltRel := O
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases go h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases go h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases go h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases go h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩

/-! ## 3. The bundle, for one program -/

/-- **An adequate simulation of one program**: the fields of `TargetAdequacyBundle` that speak of a program, at `ir` and `plan`. -/
structure AdequateFor (ir : PackedIrProg) (plan : MachPlan) : Type where
  sim : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys), TargetSyscallWf sys →
    PackedSegmentSimSpec host.machine packedSemantics ir sys
  units : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat),
    (sim s host hsys).endsUnit pc = true
  accepts : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) {vm : VmState}
    {m : ArmHostedState}, EntryState ir vm → Entered host vm m → (sim s host hsys).entryRel { vm := vm } m
  loads : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {st : PackedIrState} {m : ArmHostedState}, (sim s host hsys).entryRel st m → codeLoaded s m (compileArm64 ir plan)
  /-- What the C caller finds: the results in the context, and after `ok` the guest's memory. -/
  holds : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel code vm m → ObservedAs sys host.env (s.fb + 192#64) s.ra code vm m.1
  /-- After `ok` the host's own side has the guest's return data. -/
  side : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys), SyscallsNotOk sys →
    ∀ {vm : VmState} {m : ArmHostedState}, (sim s host hsys).haltRel .ok vm m → m.2 = .of vm

/-- **The host exists**, for every register-only handler, and the caller can enter it. -/
theorem host_entered {s : Arm64Site} (hs : Arm64SiteWf s) {art : CompiledArtifact} (hsz : art.code.size < 2 ^ 20) {ver : Version} {cfg : AgaveConfig}
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) {vm : VmState}
    (hm : vm.mem = canonicalStackGuestMem ver (cfg.maxCallDepth * cfg.stackFrameSize)) (hr : vm.getReg 10 = 0x200000000 + cfg.stackFrameSize.toUInt64)
    (hG : cfg.enableStackFrameGaps = false) (hD : 0 < cfg.maxCallDepth) (hL : cfg.maxCallDepth < 2 ^ 31)
    (hF : cfg.stackFrameSize < 2 ^ 31) (hS : cfg.maxCallDepth * cfg.stackFrameSize ≤ 2 ^ 20) :
    ∃ (host : Arm64Host s art ver cfg sys) (m : ArmHostedState), Entered host vm m := by
  obtain ⟨base, ctx, fb, ra⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  have hd : 2 ^ 31 - 1 < 2 ^ 31 := by decide
  have hi : art.code.size < 2 ^ 31 := Nat.lt_trans hsz (by decide)
  have hw : EnvWf (callEnv (2 ^ 31 - 1) art.code) := call_wf hd hi
  have C := callState_call (ra := ra) hd hi (Nat.le_trans hS (by decide)) hm
  refine ⟨⟨callEnv (2 ^ 31 - 1) art.code, registerHost ver _ hw hsys, registerHost_serves _ _ _ hsys, hw, rfl, call_image hi, C.room.2, ?_, show codeAt ≠ 0#64 by decide, show codeAt.toNat + 2 ^ 32 ≤ 2 ^ 64 by decide⟩,
    (callState (2 ^ 31 - 1) art.code ra vm, .of vm), ⟨C, call_at hi, rfl, fun _ => stackOk_canonical hG hD hF hS hm hr⟩⟩
  rw [call_base hd]
  show nativeAt.toNat + 192 + 80 * cfg.maxCallDepth ≤ _
  omega

theorem observed_reads {s : Arm64Site} {env : HostEnv} (hc : env.ctx = s.ctx) {code : ExitCode} {vm : VmState} {m : ArmHostedState} (h : Observed env.ctx (s.fb + 192#64) s.ra code vm m.1) :
    atCleanReturn s m ∧ (code ≠ .syscallAbort → readExitCode s m = code.toUInt32) ∧ (code = .syscallAbort → readExitCode s m ≠ 0) ∧ readRemCu s m = vm.cu ∧
    readHaltPc s m = vm.pc.toUInt64 ∧ (code = .ok → readRetR0 s m = vm.getReg 0) := by
  rw [hc] at h
  refine ⟨⟨h.err, h.pc, h.sp⟩, fun e => ?_, fun e he => h.abort e ?_, ?_, ?_, fun e => ?_⟩
  · unfold readExitCode; rw [h.exit e]
  · exact congrArg UInt32.toBitVec he
  · unfold readRemCu; rw [h.cu]; rfl
  · unfold readHaltPc; rw [h.halt]; rfl
  · unfold readRetR0; rw [h.r0 e]

/-- **Every covered program is adequate.** -/
def adequateFor {ir : PackedIrProg} {plan : MachPlan} (hC : Covered ir plan) : AdequateFor ir plan :=
  have hi : (compileArm64 ir plan).code = image ir plan := compiled_image
  have set : ∀ (s : Arm64Site) {sys : SyscallHandler} (host : Arm64Host s (compileArm64 ir plan) ir.version ir.cfg sys), TargetSyscallWf sys →
      Setting ir plan host.call s.base s.fb := fun s sys host hsys =>
    { cov := hC, serves := host.serves, img := hi ▸ host.img, wf := host.wf, room := host.room, deep := fun _ => host.deep, place := fun _ => host.place, sysWf := hsys }
  { sim := fun s sys host hsys => simOf (Linked ir plan host.call s.base (s.fb + 192#64) s.ra s.fb) (Shown host.env sys (s.fb + 192#64) s.ra)
      (linked_match (set s host hsys) (cold_served (set s host hsys) ends_shown))
    units := fun _ _ _ _ _ => rfl
    accepts := fun _ _ _ _ _ _ he e =>
      ⟨.start _ rfl he he.regsWf e.side (fun h => have k := e.stack (h.fixed hC.wf); ⟨k.writable, k.covers⟩) e.call.sp (hi ▸ e.at') e.call, hi ▸ e.at'.1⟩
    loads := fun _ _ _ _ _ _ h => by unfold codeLoaded; rw [hi]; exact h.2
    holds := fun _ _ _ _ _ _ _ h => ⟨h.1, fun hn e => (h.2 e hn).1⟩
    side := fun _ _ _ _ hn _ _ h => (h.2 rfl hn).2 }

/-- **Every program entered at an empty slot is adequate**, whatever its blocks are. -/
def emptyAdequate {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (planWf : MachPlanWf ir plan) (he : (ir.getSlot ir.entryPc == .empty) = true)
    (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) : AdequateFor ir plan :=
  have hi : (compileArm64 ir plan).code = image ir plan := by
    show applyArm64Fixups (compileArm64Full ir plan).1 (compileArm64Full ir plan).2 = _
    unfold compileArm64Full
    rw [body_phases]; rfl
  { sim := fun s _ host _ => emptySim (H := host.call) (base := s.base) (sp := s.fb + 192#64) (ra := s.ra) (fb := s.fb) F R wf planWf host.wf he
    units := fun _ _ _ _ _ => rfl
    accepts := fun _ _ _ _ _ _ hs e => ⟨_, rfl, hs, e.call.sp, hi ▸ e.at', e.call⟩
    loads := fun _ _ _ _ _ _ ⟨_, _, _, _, hat, _⟩ => by unfold codeLoaded; rw [hi]; exact hat.1
    holds := fun _ _ _ _ _ _ _ h => ⟨h.1, fun _ e => absurd e h.2⟩
    side := fun _ _ _ _ _ _ _ h => absurd rfl h.2 }

/-- **Every verified program without the optimizer is adequate**, of every version and with every entry. -/
def lifted_adequate {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    {s : Arm64Site} (hcode : codeFits s (compileArm64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)))) :
    AdequateFor (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) :=
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have canon : CanonicalPlanWf packedSemantics _ (planOf (liftVerifiedProgramWithRaw prog text)) := buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  have hfits : outputB (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) = true := hcode.2.elim (lifted_fits verified hsz) fun h => h _ _ rfl
  if he : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = true then
    have F : Fits (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) ∧
        relocOk (fin (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).1 (fin (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).2 = true := by
      unfold outputB at hfits
      rw [body_phases] at hfits
      simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at hfits
      exact ⟨⟨Nat.lt_trans hfits.1.1.1.1 (by decide), hfits.1.1.1.2⟩, hfits.1.1.2⟩
    emptyAdequate wf canon.toMachPlanWf he F.1 F.2
  else
    adequateFor (lifted_covered verified hsz (show arm64FitsB _ = true by unfold arm64FitsB; rw [Bool.eq_false_iff.mpr he, hfits]; rfl))

#trjitt_verify_axioms lifted_adequate
#trjitt_verify_axioms siteWf_inhabited
#trjitt_verify_axioms linked_match
#trjitt_verify_axioms host_entered
#trjitt_verify_axioms adequateFor
#trjitt_verify_axioms emptyAdequate

end Trjitt.Backend.Arm64AdequacyBundle
