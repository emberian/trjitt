import Trjitt.Backend.X64TxRun

/-!
# What the C caller of a compiled x86-64 image can rely on

The fields of `TargetAdequacyBundle`, for one covered program: a host exists, the C caller can enter on every start state, the simulation
accepts that entry, every state of the simulation has the image loaded, and every halt shows the caller the guest's result
(`AdequateFor`, `adequateFor`).

A `Site` is a machine and a placement, because `VerifiedTarget` reads the exit code and the meter through its `Arch`. The host knows the
configuration, so the caller's entry says that the guest stack covers the configured frames (`Entered.stack`).
-/

namespace Trjitt.Backend.X64AdequacyBundle

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle (HostCallContract HostSide registerHost registerHost_serves)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64EntryLive Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim

/-! ## 1. Machines, placements and hosts -/

/-- A machine and the place of the image, the context and the stacks. -/
structure Site where
  arch : X64Arch
  abi  : X64Abi

/-- A placement that takes every image below 1 MiB and every guest stack up to 1 MiB, at every call depth. -/
structure SiteWf (s : Site) : Prop where
  wf     : AbiWf s.abi
  code   : 2 ^ 20 ≤ s.abi.codeLen
  room   : ∀ cfg : AgaveConfig, cfg.maxCallDepth < 2 ^ 31 → StackRoom s.abi cfg
  placed : ∀ S, S ≤ 2 ^ 20 → Placed s.abi ⟨0, S, 0, 0⟩
  ptrs   : ∀ m rid, (plainLayout s.abi m).flatPtr rid ≠ 0
  tramp  : s.abi.syscallTramp ≠ 0 ∧ (∀ la57, Addr.canonical la57 s.abi.syscallTramp = true) ∧
    ¬ (s.abi.codeBase.toNat ≤ s.abi.syscallTramp.toNat ∧ s.abi.syscallTramp.toNat < s.abi.codeBase.toNat + s.abi.codeLen)
  noExt  : s.abi.extPtr = 0 ∧ s.abi.extCount = 0
  /-- The flat regions are open to stores as wholes. -/
  opens  : ∀ rid, 2 ^ 32 ≤ s.abi.opened rid
  /-- The image asks the host for every system call, so any handler will do. -/
  asks   : s.abi.answers = false

/-- Such a placement exists for every machine. -/
theorem siteWf_inhabited (arch : X64Arch) : SiteWf ⟨arch, callAbi (2 ^ 31 - 1)⟩ where
  wf := callAbi_wf _ (by decide)
  code := show 2 ^ 20 ≤ 2 ^ 31 - 4096 by decide
  room := fun cfg h => show 264 + 112 * cfg.maxCallDepth + 304 ≤ 112 * (2 ^ 31 - 1) + 4088 by omega
  placed := fun S h => callAbi_placed _ S (by decide) (by omega)
  ptrs := fun _ rid => by
    cases rid with
    | rodata => show BitVec.ofNat 64 (2 ^ 39) ≠ 0; decide
    | stack => show BitVec.ofNat 64 (2 ^ 40) ≠ 0; decide
    | heap => show BitVec.ofNat 64 (2 ^ 46) ≠ 0; decide
    | input => show BitVec.ofNat 64 (2 ^ 46) ≠ 0; decide
  tramp := ⟨show (0x500000#64 : BitVec 64) ≠ 0 by decide,
    fun la57 => show Addr.canonical la57 0x500000#64 = true by cases la57 <;> decide,
    show ¬ (2 ^ 32 ≤ 0x500000 ∧ _) by omega⟩
  noExt := ⟨rfl, rfl⟩
  opens := fun _ => Nat.le_refl _
  asks := rfl

/-- **A host** for the image `art` of a version `ver` program compiled for `cfg`: what its callbacks do, and that the placement has room. -/
structure Host (s : Site) (art : CompiledArtifact) (ver : Version) (cfg : AgaveConfig) (sys : SyscallHandler) where
  call   : HostCallContract ver s.arch.profile (oracleEnv s.abi) sys
  serves : X64StoreFault.ServesFaults call
  wf     : AbiWf s.abi
  room   : StackRoom s.abi cfg
  fits   : art.code.size ≤ s.abi.codeLen
  /-- A host that leaves the memory system calls to the image would answer them as the built-in handler does. -/
  mem    : s.abi.answers = true → X64OpSimCall.AnswersMem sys cfg

abbrev HostedState := X64Arch.MachineState × HostSide

abbrev Host.machine {s : Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler} (h : Host s art ver cfg sys) : HostMachine HostedState :=
  s.arch.oracleMachine h.call

/-- The image is in memory, executable, where the placement has it. -/
def codeLoaded (s : Site) (m : HostedState) (art : CompiledArtifact) : Prop :=
  CodeBuf.LoadedX64 s.arch.profile.feat m.1.1 s.abi.codeBase art.code

/-- Every branch displacement is encodable. -/
def codeFits (_ : Site) (art : CompiledArtifact) : Prop := 3 * art.code.size < 2 ^ 31

theorem codeFits_of_small (s : Site) (art : CompiledArtifact) (h : art.code.size < 2 ^ 20) : codeFits s art := by
  unfold codeFits; omega

/-- **The C caller has just called the image** on guest state `vm`. -/
structure Entered {s : Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler} (_ : Host s art ver cfg sys) (vm : VmState) (m : HostedState) : Prop where
  call : AbiCall s.arch.profile s.abi art.code ver cfg vm m.1.1
  side : m.2 = .of vm
  /-- The guest stack covers the configured frames, from the frame `r10` points to. -/
  stack : StackOk ver cfg vm
  units : UnitsOk vm

theorem Entered.loaded {s : Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler} {h : Host s art ver cfg sys} {vm : VmState}
    {m : HostedState} (e : Entered h vm m) : codeLoaded s m art := e.call.pre.env.loaded

/-! ## 2. The image stays loaded -/

section
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

theorem here_loaded (X : Setting arch a ir plan fast H) {vmE : VmState} {st : PackedIrState} {s : State} (h : Here arch a ir plan (edges arch ir plan) vmE st s) :
    CodeBuf.LoadedX64 arch.profile.feat s a.codeBase (compileX64 ir plan).code := by
  cases h with
  | block _ S => obtain ⟨_, _, hL⟩ := S.live (ways X).1.edge; exact hL.2.1.2
  | mid _ _ at_ =>
    obtain ⟨-, _, -, -, -, ⟨_, _, _, _, _, _, -, -, -, -, h⟩, -⟩ := at_
    exact h.env.loaded

/-- The simulation relation, at states with the image loaded. -/
def Linked (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState) (m : HostedState) : Prop :=
  At arch a ir plan fast (edges arch ir plan) H st m ∧ CodeBuf.LoadedX64 arch.profile.feat m.1.1 a.codeBase (compileX64 ir plan).code

/-- `moves_match`, with the image loaded behind the match. -/
theorem linked_match (X : Setting arch a ir plan fast H)
    {st : PackedIrState} {m : HostedState} (h : Linked arch a ir plan fast H st m) :
    (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Linked arch a ir plan fast H st' m') ∨
    ∃ code vm' k m', X64ColdMacro.HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧ ObservedWith a code vm' m' (CallFrom ir sys st vm') := by
  obtain ⟨h, hl⟩ := h
  have key : ∀ {vm0 : VmState}, Moves arch a ir plan fast (edges arch ir plan) H vm0 st m →
      (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Linked arch a ir plan fast H st' m') ∨
      ∃ code vm' k m', X64ColdMacro.HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧ ObservedWith a code vm' m' (CallFrom ir sys st vm') :=
    fun {vm0} hm => by
      rcases hm with ⟨c, st', k, m', a', vmE, ⟨st1, n, t, p⟩, w2, w3, w4, w5, wu, w6⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
      · refine .inl ⟨c, st1, k, m', t, w2, .run a' vm0 vmE n st' w3 w4 p w5 wu w6, ?_⟩
        rcases w3 with rfl | ⟨L, rfl⟩
        · exact here_loaded X w6
        · exact here_loaded (X.moved L w4) w6
      · cases hd with
        | now h => exact .inr ⟨_, _, k, t, h, hk, run, ho⟩
        | later h h' => exact .inl ⟨_, _, 0, m, h, .zero _, .ends ⟨code, vm, h', k, t, hk, run, ho.map (fun e => e.tail h)⟩, hl⟩
  cases h with
  | start vm hst he hu hF hg C => subst hst; exact key (start_moves X (ways X) he hu hF hg C)
  | ends h => exact key (vm0 := st.vm) (.inr h)
  | run a' vm0 vmE n st' mv hwf p G hu h =>
    cases p with
    | refl => exact key (here_moves X (ways X) mv hwf G hu h)
    | step t p => exact .inl ⟨_, _, 0, m, t, .zero _, .run a' vm0 vmE _ st' mv hwf p G hu h, hl⟩

/-- **The compiled image simulates a covered program**, over states with the image loaded. -/
def linkedSim (X : Setting arch a ir plan fast H) :
    PackedSegmentSimSpec (arch.oracleMachine H) packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := Linked arch a ir plan fast H
  haltRel := fun code vm m => ObservedMem a sys code vm m
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases linked_match X h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases linked_match X h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases linked_match X h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho.forget⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases linked_match X h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho.forget⟩

/-- A terminal guest step and its matching host segment. If the return fields
    differ on exhaustion, this very step made the exhausting call. -/
structure MatchesHalt {M : HostMachine HostedState} {ir : PackedIrProg} {sys : SyscallHandler}
    (sim : PackedSegmentSimSpec M packedSemantics ir sys) : Prop where
  /-- Even without a prefix, agreement holds for every related return when
      no handler reply can account for this final VM. -/
  side : ∀ {vm t}, sim.haltRel .outOfCompute vm t →
    (∀ (st : PackedIrState) hash (w : VmState), ¬ st.vm.cu ≤ 0 → vm = { w with pc := st.vm.pc } →
      sys hash (syscallVm st) ≠ .halt .outOfCompute w) → t.2 = .of vm
  /-- On a matched step we require the actual dispatch, including its hash. -/
  step : ∀ {st m code vm}, sim.entryRel st m → X64ColdMacro.HaltsAt ir sys code vm st →
    ∃ k t, 1 ≤ k ∧ StepN M k m t ∧ sim.haltRel code vm t ∧
      (code = .outOfCompute → t.2 = .of vm ∨ ExhaustingCall ir sys st vm)

theorem side_of_no_reply {vm : VmState} {t : HostedState} (h : ObservedMem a sys .outOfCompute vm t)
    (none : ∀ (st : PackedIrState) hash (w : VmState), ¬ st.vm.cu ≤ 0 → vm = { w with pc := st.vm.pc } →
      sys hash (syscallVm st) ≠ .halt .outOfCompute w) : t.2 = .of vm := by
  rcases h.2.2 rfl with eq | ⟨_, st, pos, _, _, hash, w, _, ans, final⟩
  · exact eq
  · exact absurd ans (none st hash w pos final)

theorem linked_calls (X : Setting arch a ir plan fast H) : MatchesHalt (linkedSim X) := by
  refine ⟨fun {_ _} h => side_of_no_reply (a := a) (sys := sys) h, ?_⟩
  intro st m code vm h hs
  rcases linked_match X h with ⟨_, _, _, _, ht, _⟩ | ⟨ec, w, k, t, hh, hk, run, ho⟩
  · rcases ht with ⟨ht, _⟩ | ⟨_, ht, _⟩ <;> rcases hs with hs | ⟨_, _, hs⟩ <;>
      rw [ht] at hs <;> cases hs
  · have eq : code = ec ∧ vm = w := by
      rcases hh with hh | ⟨_, _, hh⟩ <;> rcases hs with hs | ⟨_, _, hs⟩ <;>
        rw [hs] at hh <;> cases hh <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨k, t, hk, run, ho.forget, fun e => (ho.2.2 e).imp_right fun c => c.now hs⟩

end

/-! ## 3. The bundle, for one program -/

/-- **An adequate simulation of one program**: the fields of `TargetAdequacyBundle` that speak of a program, at `ir` and `plan`. -/
structure AdequateFor (ir : PackedIrProg) (plan : MachPlan) : Type where
  sim : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys), TargetSyscallWf sys →
    PackedSegmentSimSpec host.machine packedSemantics ir sys
  /-- It speaks of every state the guest passes through. -/
  units : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) (pc : Nat),
    (sim s host hsys).endsUnit pc = true
  /-- For every register-only handler there is a host, and the caller can enter it. -/
  nonvacuous : ∀ (s : Site) {sys : SyscallHandler} {vm : VmState}, SiteWf s → RegisterSyscalls sys → UnitsOk vm →
    vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize) →
    vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64 → ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2 ^ 20 →
    (compileX64 ir plan).code.size < 2 ^ 20 →
    ∃ (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (m : HostedState), Entered host vm m
  accepts : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys) {vm : VmState}
    {m : HostedState}, EntryState ir vm → Entered host vm m → (sim s host hsys).entryRel { vm := vm } m
  loads : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {st : PackedIrState} {m : HostedState}, (sim s host hsys).entryRel st m → codeLoaded s m (compileX64 ir plan)
  observes : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {code : ExitCode} {vm : VmState} {m : HostedState}, (sim s host hsys).haltRel code vm m →
    atCleanReturn s.abi m.1.1 ∧ (code ≠ .syscallAbort → readExitCode s.abi m.1.1 = code.toUInt32) ∧
    (code = .syscallAbort → readExitCode s.abi m.1.1 ≠ 0) ∧ readRemCu s.abi m.1.1 = vm.cu ∧
    (code ≠ .outOfCompute → readHaltPc s.abi m.1.1 = vm.pc.toUInt64) ∧ (code = .ok → readRetR0 s.abi m.1.1 = vm.getReg 0)
  /-- After `ok` the guest's final memory is in the caller's hands, and its return data on the host's side. -/
  final : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys)
    {vm : VmState} {m : HostedState}, (sim s host hsys).haltRel .ok vm m → X64ProgramMem.HostReads s.abi vm.mem m.1.1 ∧ m.2 = .of vm
  /-- At a matched halt only the dispatched syscall may account for a discrepancy on exhaustion. -/
  calls : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) (hsys : TargetSyscallWf sys),
    MatchesHalt (sim s host hsys)

/-- The stack of the start states covers the configured frames. -/
theorem stackOk_canonical {ver : Version} {cfg : AgaveConfig} (hG : cfg.enableStackFrameGaps = false) (hD : 0 < cfg.maxCallDepth)
    (hF : cfg.stackFrameSize < 2 ^ 31) (hS : cfg.maxCallDepth * cfg.stackFrameSize ≤ 2 ^ 20) {vm : VmState}
    (hm : vm.mem = canonicalStackGuestMem ver (cfg.maxCallDepth * cfg.stackFrameSize))
    (hr : vm.getReg 10 = 0x200000000 + cfg.stackFrameSize.toUInt64) : StackOk ver cfg vm := by
  have hsz : vm.mem.stack.data.size = cfg.maxCallDepth * cfg.stackFrameSize := by rw [hm]; exact canonicalStackGuestMem_stack_size _ _
  have h64 : cfg.stackFrameSize.toUInt64.toNat = cfg.stackFrameSize := by simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h10 : (vm.getReg 10).toNat = 0x200000000 + cfg.stackFrameSize := by
    rw [hr, UInt64.toNat_add, h64, show (0x200000000 : UInt64).toNat = 0x200000000 from rfl]; omega
  have hb : (callFrameBump ver cfg).toNat ≤ cfg.stackFrameSize := by
    unfold callFrameBump
    rw [hG]
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_eq h64
  have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
  obtain ⟨d, hd⟩ : ∃ d, cfg.maxCallDepth = d + 1 := ⟨cfg.maxCallDepth - 1, by omega⟩
  have hmul : cfg.maxCallDepth * cfg.stackFrameSize = d * cfg.stackFrameSize + cfg.stackFrameSize := by rw [hd, Nat.succ_mul]
  have hi : maxFrameIdx cfg = d := by unfold maxFrameIdx; omega
  have hle : d * (callFrameBump ver cfg).toNat ≤ d * cfg.stackFrameSize := Nat.mul_le_mul_left _ hb
  refine ⟨by rw [hm]; rfl, by omega, ⟨by rw [eb, h10]; exact Nat.le_refl _, ?_, by rw [eb]; omega⟩⟩
  rw [eb, h10, hi, hsz, hmul]; omega

/-- **The host exists.** -/
theorem host_entered {s : Site} (hs : SiteWf s) {art : CompiledArtifact} (hsz : art.code.size < 2 ^ 20) {ver : Version} {cfg : AgaveConfig}
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) {vm : VmState} (hu : UnitsOk vm)
    (hm : vm.mem = canonicalStackGuestMem ver (cfg.maxCallDepth * cfg.stackFrameSize)) (hr : vm.getReg 10 = 0x200000000 + cfg.stackFrameSize.toUInt64)
    (hG : cfg.enableStackFrameGaps = false) (hD : 0 < cfg.maxCallDepth) (hL : cfg.maxCallDepth < 2 ^ 31)
    (hF : cfg.stackFrameSize < 2 ^ 31) (hS : cfg.maxCallDepth * cfg.stackFrameSize ≤ 2 ^ 20) :
    ∃ (host : Host s art ver cfg sys) (m : HostedState), Entered host vm m := by
  have hc := hs.code
  have hst := stackOk_canonical hG hD hF hS hm hr
  refine ⟨⟨registerHost ver s.arch.profile (oracleEnv s.abi) hsys, registerHost_serves _ _ _ hsys, hs.wf, hs.room _ hL, by omega,
    fun h => absurd (hs.asks.symm.trans h) (by decide)⟩,
    ((abiEntry s.abi art.code 0 vm, 0), .of vm), ⟨?_, rfl, hst, hu⟩⟩
  clear hst
  generalize cfg.maxCallDepth * cfg.stackFrameSize = S at hm hS
  have hst : vm.mem.stack.data.size = S := by rw [hm]; exact canonicalStackGuestMem_stack_size ver S
  have hlens : RegionLens.ofMem vm.mem = ⟨0, S, 0, 0⟩ := by unfold RegionLens.ofMem; rw [hst, hm]; rfl
  refine abiCall_of_placed hs.wf (hs.room cfg hL) (by rw [hlens]; exact hs.placed S hS) ?_ (by omega) (hs.ptrs _) hs.tramp.1 hs.tramp.2.1 hs.tramp.2.2
    hs.noExt.1 hs.noExt.2 fun rid => Nat.le_trans ?_ (hs.opens rid)
  rotate_left
  · cases rid with
    | stack => show vm.mem.stack.data.size ≤ _; omega
    | rodata => rw [hm]; exact Nat.zero_le _
    | heap => rw [hm]; exact Nat.zero_le _
    | input => rw [hm]; exact Nat.zero_le _
  refine ⟨by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, fun rid => ?_, by rw [hm]; rfl⟩
  cases rid with
  | stack => show vm.mem.stack.data.size ≤ _; omega
  | rodata => rw [hm]; exact Nat.zero_le _
  | heap => rw [hm]; exact Nat.zero_le _
  | input => rw [hm]; exact Nat.zero_le _

/-- **Every covered program is adequate.** -/
def adequateFor {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (C : X64ProgramSim.Covered ir plan fast) : AdequateFor ir plan :=
  have set : ∀ (s : Site) {sys : SyscallHandler} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys), TargetSyscallWf sys →
      Setting s.arch s.abi ir plan fast host.call := fun s sys host hsys =>
    ⟨C, host.serves, hsys, host.wf, host.room, host.fits, host.mem, hsys.units⟩
  { sim := fun s _ host hsys => linkedSim (set s host hsys)
    units := fun _ _ _ _ _ => rfl
    nonvacuous := fun _ _ _ hs hsys hu hm hr hS hsz =>
      host_entered hs hsz hsys hu hm hr C.wf.noGaps C.wf.callDepth_pos C.wf.callDepth_lt C.wf.frameSize_lt hS
    accepts := fun _ _ _ _ _ _ he e => ⟨.start _ rfl he e.units (fun _ => e.stack) e.side e.call, e.loaded⟩
    loads := fun _ _ _ _ _ _ h => h.2
    observes := fun _ _ _ _ _ _ _ h => ⟨h.1.clean, h.1.exit, h.1.abort, h.1.cu, h.1.haltPc, h.1.r0⟩
    final := fun _ _ _ _ _ _ h => h.2.1 rfl
    calls := fun s _ host hsys => linked_calls (set s host hsys) }

#trjitt_verify_axioms siteWf_inhabited
#trjitt_verify_axioms linked_match
#trjitt_verify_axioms linked_calls
#trjitt_verify_axioms host_entered
#trjitt_verify_axioms stackOk_canonical
#trjitt_verify_axioms adequateFor

end Trjitt.Backend.X64AdequacyBundle
