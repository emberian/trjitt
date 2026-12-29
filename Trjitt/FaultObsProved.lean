import Trjitt.ExportsProved
import Trjitt.FaultReturn
import Trjitt.FaultQuick

/-!
# Faults at the C boundary and admissible images

The size test is on output bytes. The unit test is on the signed word the
host supplies at entry. Both are independent of the verified text.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports
open Trjitt.Backend.TargetCfgSim

section
variable {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer : UInt32} {textVaddr : UInt64}
  {maxCallDepth stackFrameSize : UInt32} {gaps : UInt8} {syscallKeys funcKeysAndPcs order : ByteArray}

theorem rejectImage_x64 (b : ByteArray) :
    rejectImage 2 b = false ↔ b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  simp [rejectImage, ByteArray.isEmpty, Nat.not_le]

theorem rejectImage_arm64 (b : ByteArray) : rejectImage 1 b = b.isEmpty := by
  simp [rejectImage]

theorem code_x64_oversize {ver : Version} {b : ByteArray} (hv : Version.ofFlags sbpfVer = some ver)
    (hb : verifyAndCompilePackedWithWorkers workers.toNat #[] o ver (AgaveConfig.forVersion ver) code startPc.toNat 2 = .ok b)
    (h : 2 ^ 31 ≤ 3 * b.size) :
    compileCodeCAbiPresetWorkers workers o code startPc sbpfVer 2 = ((-7 : Int64).toUInt64, ByteArray.empty) := by
  simp [compileCodeCAbiPresetWorkers, hv, hb, rejectImage, h]

theorem config_x64_oversize {ver : Version} {b : ByteArray} (hv : Version.ofFlags sbpfVer = some ver)
    (hb : verifyAndCompilePackedWithWorkers workers.toNat (orderOf order) o ver
      (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) code startPc.toNat 2 = .ok b)
    (h : 2 ^ 31 ≤ 3 * b.size) :
    compileCodeWithConfigCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize gaps order =
      ((-7 : Int64).toUInt64, ByteArray.empty) := by
  simp [compileCodeWithConfigCAbiPresetWorkers, hv, hb, rejectImage, h]

theorem code_x64_size
    (h : (compileCodeCAbiPresetWorkers workers o code startPc sbpfVer 2).1 = 0) :
    let b := (compileCodeCAbiPresetWorkers workers o code startPc sbpfVer 2).2
    b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  unfold compileCodeCAbiPresetWorkers at h ⊢
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (verifyErrorToCode_ne_zero _)
  split at h
  · exact absurd h (by decide)
  · rename_i hn
    rw [ite_eq_right hn]
    exact (rejectImage_x64 _).mp (Bool.eq_false_iff.mpr hn)

theorem config_x64_size
    (h : (compileCodeWithConfigCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize gaps order).1 = 0) :
    let b := (compileCodeWithConfigCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize gaps order).2
    b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  unfold compileCodeWithConfigCAbiPresetWorkers at h ⊢
  split at h
  · exact absurd h (by decide)
  dsimp only at h ⊢
  split at h
  · exact absurd h (verifyErrorToCode_ne_zero _)
  split at h
  · exact absurd h (by decide)
  · rename_i hn
    rw [ite_eq_right hn]
    exact (rejectImage_x64 _).mp (Bool.eq_false_iff.mpr hn)

/-- No premises on input length, version, layout, workers, or configuration. -/
theorem registries_export_x64_size
    (h : (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs order).1 = 0) :
    let b := (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs order).2
    b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  rw [compileCodeWithRegistriesCAbiPresetWorkers_def] at h ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none => rw [hv] at h; exact absurd (show (-2 : Int64).toUInt64 = 0 from h) (by decide)
  | some ver => rw [hv] at h; exact config_x64_size h

end

/-- The test in `cabi_units_ok`, on a signed 64-bit word. -/
def entryUnits (cu : Int64) : Bool := decide (0 ≤ cu ∧ cu < 4611686018427387904)

theorem entryUnits_iff (v : VmState) : entryUnits v.cu = true ↔ UnitsOk v := by
  simp only [entryUnits, decide_eq_true_eq, UnitsOk, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]
  rfl

open X64AdequacyBundle in
/-- Apart from the other ABI requirements, the word at +0x58 suffices. -/
theorem entered_of_guard {s : Site} {art : CompiledArtifact} {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (host : Host s art ver cfg sys) {vm : VmState} {m : HostedState}
    (call : X64EntryLive.AbiCall s.arch.profile s.abi art.code ver cfg vm m.1.1)
    (side : m.2 = .of vm) (stack : X64ProgramSim.StackOk ver cfg vm)
    (guard : entryUnits (X64Adequacy.readRemCu s.abi m.1.1) = true) : Entered host vm m := by
  have hw : X64Adequacy.readRemCu s.abi m.1.1 = vm.cu :=
    congrArg Int64.ofBitVec (call.pre.ctx.word 11 (by decide))
  rw [hw] at guard
  exact ⟨call, side, stack, (entryUnits_iff vm).mp guard⟩

/-! ## Reading a fault through the reported PC

The reference interpreter has three scalar fields. The two backends expose a
32-bit kind. The width and access class are determined by the verified slot
alone (the target configuration has no stack gaps). Addresses and signed
division use the guest operands as well. A handler can itself return any of
these exit codes, with arbitrary fields.
-/

/-- Before projecting to `VmExitObsEq`, the quick optimizer preserves every non-OOC halt outcome
    in full, including all registers and fault address, width and kind. -/
theorem Text.quick_run_halt (T : Text) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) {vm v : VmState} {c : ExitCode} (hc : c ≠ .outOfCompute) (h : T.Starts vm)
    (hr : Sbpf.runFuel T.prog sys fuel vm = .halt c v) :
    packedSemantics.runFuel (T.ir .quick) sys fuel vm = .halt c v :=
  OptPreset.quick_exact_halt (liftVerifiedProgramWithRaw T.prog T.text) sys hsys fuel vm v c hc
    ⟨h.regs, h.pc, h.frames⟩
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok (by have := T.small; omega) sys fuel vm).trans hr)

namespace Fault

def Asked (c : ExitCode) : Prop :=
  c = .accessViolation ∨ c = .divByZeroOrOverflow ∨ c = .syscallAbort ∨ c = .invalidCallTarget

theorem Asked.ne_ok {c : ExitCode} (h : Asked c) : c ≠ .ok := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem Asked.ne_ooc {c : ExitCode} (h : Asked c) : c ≠ .outOfCompute := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- What the verified slot tells the caller. Only a division needs the
    operands to classify the kind. -/
inductive Site where
  | access (width : MemWidth) (store : Bool) (base : Reg) (off : Int16)
  | division (kind : (Reg → UInt64) → UInt8)
  | unsupported
  | indirect
  | syscall (hash : UInt32)
  | other

def site : Option Insn → Site
  | some (.ldx w _ r off) => .access w false r off
  | some (.stx w r _ off) | some (.stImm w r off _) => .access w true r off
  | some (.alu64Imm op r i) => .division fun g => divFaultKind64 op (g r) (sext32To64 i)
  | some (.alu64Reg op r s) => .division fun g => divFaultKind64 op (g r) (g s)
  | some (.alu32Imm op r i) => .division fun g => divFaultKind32 op (g r) (sext32To64 i)
  | some (.alu32Reg op r s) => .division fun g => divFaultKind32 op (g r) (g s)
  | none | some (.callImm _) => .unsupported
  | some (.callReg _) => .indirect
  | some (.callSyscall hash) => .syscall hash
  | _ => .other

def av (w : MemWidth) (store : Bool) (base : Reg) (off : Int16) (g : Reg → UInt64) : Fields :=
  ⟨g base + (Int64.ofInt off.toInt).toUInt64, w.bytes.toUInt32,
    (if store then FAULT_STORE_AV else FAULT_LOAD_AV).toUInt32⟩

/-- `callReg` can fail without writing a kind. A callback can supply its own
    classification. Its halt is recorded separately below. -/
def Instruction (c : ExitCode) (v : VmState) : Site → Prop
  | .access w store base off => c = .accessViolation ∧ Fields.ofVm v = av w store base off v.getReg
  | .division k => c = .divByZeroOrOverflow ∧ v.faultKind = k v.getReg
  | .unsupported => c = .invalidCallTarget ∧ v.faultKind = FAULT_UNSUPPORTED_INSN
  | .indirect => c = .invalidCallTarget
  | _ => False

/-- Change only halting calls returning this specific state (up to the PC
    overwritten by the caller). This is a proof device for both pipelines. -/
noncomputable def mark (sys : SyscallHandler) (v : VmState) : SyscallHandler := by
  classical
  exact fun hash x =>
    match sys hash x with
    | .cont w => .cont w
    | .halt c w => if { w with pc := v.pc } = v then .halt .ok w else .halt c w

theorem mark_wf {sys : SyscallHandler} (h : SyscallPcWf sys) (v : VmState) : SyscallPcWf (mark sys v) := by
  intro hash x w hr hs
  unfold mark at hs
  split at hs
  · rename_i e; cases hs; exact h _ _ _ hr e
  · split at hs <;> cases hs

/-- A changed outcome identifies the entire terminal callback state, since
    all continuing answers are unchanged. This covers spans and short fuel. -/
theorem marked (p : PackedIrProg) (sys : SyscallHandler) (v : VmState) (n : Nat) (s : PackedIrState)
    {c : ExitCode} {w : VmState} (h : packedSemantics.runState p sys n s = .halt c w)
    (ne : packedSemantics.runState p (mark sys v) n s ≠ .halt c w) : { w with pc := v.pc } = v := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [PackedSemantics.runState] at h ne; contradiction
    | succ n =>
      rw [ReturnData.run_succ] at h ne
      cases ReturnData.shape p s with
      | own o he _ =>
        rw [he sys] at h
        rw [he _] at ne
        cases o with
        | halt => exact absurd h ne
        | haltSpan => exact absurd h ne
        | cont s' => exact ih n (by omega) s' h ne
        | contSpan d s' _ =>
          dsimp only at h ne
          split at h <;> rename_i hd
          · rw [ite_eq_left hd] at ne
            exact ih (n - d) (by omega) s' h ne
          · rw [ite_eq_right hd] at ne
            contradiction
      | call hash x pc f _ _ he =>
        rw [he sys] at h
        rw [he _, mark] at ne
        cases hx : sys hash x with
        | cont u =>
          rw [hx] at h ne
          exact ih n (by omega) (PackedIrState.clearWins u (f u)) h ne
        | halt e u =>
          rw [hx] at h ne
          dsimp only [ReturnData.after] at h ne
          cases h
          by_cases hu : { u with pc := v.pc } = v
          · exact hu
          · rw [ite_eq_right hu] at ne
            exact absurd rfl ne

def Callback (sys : SyscallHandler) (c : ExitCode) (v : VmState) : Site → Prop
  | .syscall hash => ∃ x w, x.pc = v.pc + 1 ∧ sys hash x = .halt c w ∧ { w with pc := v.pc } = v
  | _ => False

theorem step_cont {p : VerifiedProgram} {sys : SyscallHandler} {v s t : VmState}
    (h : stepInsn p sys s = .cont t) : stepInsn p (mark sys v) s = .cont t := by
  unfold stepInsn at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hcu hpc _ i _
  rw [ite_eq_right hcu, ite_eq_right hpc]
  cases i <;> try exact h
  dsimp only at h ⊢
  split at h
  · rename_i hc; unfold mark; rw [hc]; exact h
  · contradiction

set_option maxHeartbeats 800000 in
theorem origin {p : VerifiedProgram} {sys : SyscallHandler} {fuel : Nat} {s v : VmState} {c : ExitCode}
    (hg : p.cfg.enableStackFrameGaps = false) (hc : Asked c) (h : Sbpf.runFuel p sys fuel s = .halt c v) :
    v.pc < p.numSlots ∧ (Instruction c v (site p.insns[v.pc]!) ∨
      (Callback sys c v (site p.insns[v.pc]!) ∧ Sbpf.runFuel p (mark sys v) fuel s = .halt .ok v)) := by
  induction fuel generalizing s with
  | zero => rw [Sbpf.runFuel] at h; cases h; exact (hc.ne_ooc rfl).elim
  | succ n ih =>
    rw [Sbpf.runFuel] at h ⊢
    cases hs : stepInsn p sys s with
    | cont t =>
      rw [hs] at h
      rw [step_cont (v := v) hs]
      exact ih h
    | halt e t =>
      rw [hs] at h
      cases h
      unfold stepInsn at hs ⊢
      split at hs
      · cases hs; exact (hc.ne_ooc rfl).elim
      split at hs
      · cases hs; simp [Asked] at hc
      rename_i hcu hpc
      rw [ite_eq_right hcu, ite_eq_right hpc]
      have lt : s.pc < p.numSlots := Nat.lt_of_not_ge hpc
      split at hs
      · rename_i hi; cases hs
        exact ⟨lt, .inl (by dsimp only; rw [hi]; exact ⟨rfl, rfl⟩)⟩
      rename_i i hi
      cases i
      case callSyscall hash =>
        dsimp only at hs
        split at hs
        · contradiction
        · rename_i x w hw
          cases hs
          refine ⟨lt, .inr ⟨?_, ?_⟩⟩
          · dsimp only; rw [hi]
            exact ⟨_, _, rfl, hw, rfl⟩
          · simp only [mark, hw, ↓reduceIte]
      all_goals
        dsimp only at hs
        try simp only [MemRegion.isStackGapFault, hg, Bool.not_false, Bool.true_or, ↓reduceIte] at hs
        repeat' split at hs
        all_goals first
          | contradiction
          | (cases hs; simp [Asked] at hc; done)
          | (cases hs; refine ⟨lt, .inl ?_⟩; dsimp only; rw [hi]; simp [site, Instruction, Fields.ofVm, av, MemRegion.isStackGapFault, hg, VmState.getReg])

/-- The cause at the *reported* PC. The host receives a valid slot even if
    the handler rewrites its own PC. On a halting callback the optimized VM
    agrees in every field, including all three fault fields. -/
structure Located (T : Text) (o : OptPreset) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (pc : UInt64) (c : ExitCode) (v : VmState) : Prop where
  bound : pc.toNat < T.prog.numSlots
  exactPc : pc.toNat = v.pc
  quick : packedSemantics.runFuel (T.ir .quick) sys fuel s = .halt c v
  cause : Instruction c v (site T.prog.insns[pc.toNat]!) ∨
    (Callback sys c v (site T.prog.insns[pc.toNat]!) ∧ packedSemantics.runFuel (T.ir o) sys fuel s = .halt c v)

theorem locate (T : Text) (o : OptPreset) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {fuel : Nat} {s v : VmState} {c : ExitCode} (hs : T.Starts s) (hc : Asked c)
    (hr : Sbpf.runFuel T.prog sys fuel s = .halt c v) :
    Located T o sys fuel s v.pc.toUInt64 c v := by
  obtain ⟨_, cfg, slots, _⟩ := verifyProgramWithConfig_raw_operandOk T.ok
  obtain ⟨hlt, cause⟩ := origin (cfg ▸ T.hcfg.noGaps) hc hr
  have pc : v.pc.toUInt64.toNat = v.pc := by
    change v.pc % 2 ^ 64 = v.pc
    apply Nat.mod_eq_of_lt
    have := T.small
    omega
  refine ⟨by rw [pc]; exact hlt, pc, ?_, ?_⟩
  · exact T.quick_run_halt hsys.pcWf fuel hc.ne_ooc hs hr
  rw [pc]
  rcases cause with hi | ⟨hcb, hm⟩
  · exact .inl hi
  refine .inr ⟨hcb, ?_⟩
  obtain ⟨w, hw, ho⟩ := T.runs o hsys hs hr
  have test := o.pass.sound (liftVerifiedProgramWithRaw T.prog T.text) (mark sys v)
    (mark_wf hsys.pcWf v) fuel s ⟨hs.regs, hs.pc, hs.frames⟩
  rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok (by have := T.small; omega) _ _ _, hm] at test
  have ne : packedSemantics.runFuel (T.ir o) (mark sys v) fuel s ≠ .halt c w := by
    intro same
    rw [same] at test
    exact hc.ne_ok test.1
  have eq := marked (T.ir o) sys v fuel { vm := s } hw ne
  rw [← ho.1] at eq
  exact hw.trans (congrArg (StepOutcome.halt c) eq)

/-- A syscall abort identifies the handler and its entire answer. The
    callback's concrete nonzero exit word is outside `SyscallHandler`. -/
theorem Located.abort {T : Text} {o : OptPreset} {sys : SyscallHandler} {fuel : Nat} {s v : VmState} {pc : UInt64}
    (h : Located T o sys fuel s pc .syscallAbort v) :
    (∃ hash x w, T.prog.insns[pc.toNat]! = some (.callSyscall hash) ∧ x.pc = pc.toNat + 1 ∧
      sys hash x = .halt .syscallAbort w ∧ {w with pc := pc.toNat} = v) ∧
      packedSemantics.runFuel (T.ir o) sys fuel s = .halt .syscallAbort v := by
  have cause := h.cause
  generalize hi : T.prog.insns[pc.toNat]! = i at cause
  cases i with
  | none => simp [site, Instruction, Callback] at cause
  | some i =>
    cases i <;> simp [site, Instruction, Callback] at cause
    obtain ⟨⟨x, hx, w, hw, hv⟩, he⟩ := cause
    exact ⟨⟨_, x, w, rfl, by rw [h.exactPc]; exact hx, hw, by rw [h.exactPc]; exact hv⟩, he⟩

/-- Only architecturally meaningful fields are compared. -/
def Matches (f : Fields) (c : ExitCode) (v : VmState) : Prop :=
  match c with
  | .accessViolation => f = Fields.ofVm v
  | .divByZeroOrOverflow | .invalidCallTarget => f.kind = v.faultKind.toUInt32
  | _ => True

/-- An independent check at the reported PC given the guest operands.
    The width and load/store bit are available without any registers.
    A callback supplies its own diagnostics. An indirect call can leave
    stale fields. Return `none` where there is no check. -/
def audit (i : Site) (g : Reg → UInt64) (f : Fields) : Option Bool :=
  match i with
  | .access w store base off => some (decide (f = av w store base off g))
  | .division k => some (decide (f.kind = (k g).toUInt32))
  | .unsupported => some (decide (f.kind = FAULT_UNSUPPORTED_INSN.toUInt32))
  | _ => none

/-- What a host can do with fault fields `f` it was handed, whatever they are:
    at a direct fault both outcomes of the check are exact. Its inputs include
    the guest operands. No equality of registers on failure is required of the
    native image or inferred from `Reads`. This is about the check and not about
    `f`: `Located.report` gives it for every `f`. -/
structure Report (T : Text) (o : OptPreset) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (pc : UInt64) (c : ExitCode) (v : VmState) (f : Fields) : Prop extends Located T o sys fuel s pc c v where
  checked : ∀ b, audit (site T.prog.insns[pc.toNat]!) v.getReg f = some b → (b = true ↔ Matches f c v)
  unchecked : audit (site T.prog.insns[pc.toNat]!) v.getReg f = none →
    (site T.prog.insns[pc.toNat]! = .indirect ∧ c = .invalidCallTarget) ∨
    (Callback sys c v (site T.prog.insns[pc.toNat]!) ∧ packedSemantics.runFuel (T.ir o) sys fuel s = .halt c v)

/-- The check judges any fields rightly. Nothing here says which fields a machine wrote. -/
theorem Located.report {T : Text} {o : OptPreset} {sys : SyscallHandler} {fuel : Nat} {s v : VmState}
    {pc : UInt64} {c : ExitCode} (h : Located T o sys fuel s pc c v) (f : Fields) :
    Report T o sys fuel s pc c v f := by
  refine ⟨h, ?_, ?_⟩
  · intro b hb
    have cause := h.cause
    generalize site T.prog.insns[pc.toNat]! = i at cause hb
    cases i <;> simp only [audit, Option.some.injEq, reduceCtorEq] at hb <;> try contradiction
    all_goals
      simp [Instruction, Callback] at cause
      obtain ⟨rfl, he⟩ := cause
      rw [← hb]
      first
      | simp [Matches, he]
      | simp [Matches, Fields.ofVm, he]
  · have cause := h.cause
    generalize site T.prog.insns[pc.toNat]! = i at cause ⊢
    cases i <;> simp_all [audit, Instruction, Callback]

/-- A diagnostic check with no access to the interpreter's final state.
    Pure replay supplies the guest operands even when the original image
    was built with the full optimizer. The C entry point does no replay. -/
def replay (T : Text) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (pc : UInt64) (f : Fields) : Option Bool :=
  match packedSemantics.runFuel (T.ir .quick) sys fuel s with
  | .cont _ => none
  | .halt _ v => audit (site T.prog.insns[pc.toNat]!) v.getReg f

/-- For a direct AV, division or unsupported slot the check is complete
    as well as sound. Every unchecked case has a specific cause. -/
theorem Report.replay_spec {T : Text} {o : OptPreset} {sys : SyscallHandler} {fuel : Nat} {s v : VmState}
    {pc : UInt64} {c : ExitCode} {f : Fields} (h : Report T o sys fuel s pc c v f) :
    match replay T sys fuel s pc f with
    | some true => Matches f c v
    | some false => ¬ Matches f c v
    | none => (site T.prog.insns[pc.toNat]! = .indirect ∧ c = .invalidCallTarget) ∨
      (Callback sys c v (site T.prog.insns[pc.toNat]!) ∧ packedSemantics.runFuel (T.ir o) sys fuel s = .halt c v) := by
  unfold replay
  rw [h.quick]
  dsimp only
  cases he : audit (site T.prog.insns[pc.toNat]!) v.getReg f with
  | none => exact h.unchecked he
  | some b =>
    cases b
    · exact fun e => Bool.false_ne_true ((h.checked _ he).mpr e)
    · exact (h.checked _ he).mp rfl

/-- The two projected relations allow *arbitrary* fault fields. This
    is a fact about the interfaces, independent of reachability. -/
theorem projections (v : VmState) (c : ExitCode) (addr : UInt64) (len : UInt32) (kind : UInt8) :
    let w := {v with faultVaddr := addr, faultLen := len, faultKind := kind}
    OutcomeObsEq (.halt c w) (.halt c v) ∧ Trjitt.EndToEnd.VmExitObsEq c w v :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem abort_reads (v : VmState) (e : UInt32) (r : UInt64) :
    Reads e v.cu v.pc.toUInt64 r .syscallAbort v ↔ e ≠ 0 :=
  ⟨fun h => h.abort rfl, fun h => ⟨fun he => (he rfl).elim, fun _ => h, rfl, fun _ => rfl, by simp⟩⟩

end Fault

/-- x86-64 fault returns are never the fuel-cut alternative of `image_x64`.
    The halt PC the machine wrote identifies the fault in the original verified
    text. Of the fault address, width and kind at `+0xF8` to `+0x108` this says
    nothing: `X64Adequacy.HaltRel`, through which every exit of the image is
    proved, does not carry them. -/
theorem image_x64_faults (T : Text) (o : OptPreset) {order : Array UInt32}
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState}
    (hvm : T.Starts vm) (hm : X64AdequacyBundle.Entered host vm m)
    (hc : Fault.Asked code) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1)
        (X64Adequacy.readHaltPc s.abi m'.1.1) (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF ∧
      Fault.Located T o sys fuel vm (X64Adequacy.readHaltPc s.abi m'.1.1) code vmF := by
  rcases image_x64 T o hcode hsys host hvm hm hrun with ⟨k, t, hk, run, ret, r⟩ | ⟨e, _⟩
  · exact ⟨k, t, hk, run, ret, r, by rw [r.haltPc hc.ne_ooc]; exact Fault.locate T o hsys hvm hc hrun⟩
  · exact (hc.ne_ooc e).elim

/-- ARM64 gives the same fault location, by the halt PC the machine wrote. The fault fields are as on x86-64: not in
    `Arm64Live.Observed`, so not here. -/
theorem image_arm64_faults (T : Text) (o : OptPreset) {order : Array UInt32}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    {s : Arm64AdequacyBundle.Arm64Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState}
    (hvm : T.Starts vm) (hm : Arm64AdequacyBundle.Entered host vm m)
    (hc : Fault.Asked code) (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m')
        (Arm64AdequacyBundle.readHaltPc s m') (Arm64AdequacyBundle.readRetR0 s m') code vmF ∧
      Fault.Located T o sys fuel vm (Arm64AdequacyBundle.readHaltPc s m') code vmF := by
  rcases image_arm64 T o hcode hsys host hvm hm hrun with ⟨k, t, hk, run, ret, r⟩ | ⟨e, _⟩
  · exact ⟨k, t, hk, run, ret, r, by rw [r.haltPc hc.ne_ooc]; exact Fault.locate T o hsys hvm hc hrun⟩
  · exact (hc.ne_ooc e).elim

open X64AdequacyBundle in
/-- Apply the guards to the actual registry export, then take a machine
    run. No hypothesis about branch reach or the abstract VM's unit count.
    The other entry, configuration and text assumptions are unchanged. -/
theorem registries_x64_ends {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64}
    {sbpfVer : UInt32} {textVaddr : UInt64} {maxCallDepth stackFrameSize : UInt32} {syscallKeys funcKeysAndPcs order : ByteArray}
    (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).1 = 0) :
    ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧
      T.entry = startPc.toNat ∧ T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver syscallKeys funcKeysAndPcs code ∧
      let art := compileFor 2 (orderOf order) (T.ir o) (planFor (T.ir o))
      (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer 2 textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).2 = art.code ∧
      art.code.size ≠ 0 ∧ 3 * art.code.size < 2 ^ 31 ∧
      ∀ {s : Site} {sys : SyscallHandler}, TargetSyscallWf sys → ∀ (host : Host s art T.ver T.cfg sys)
        {fuel : Nat} {vm vmF : VmState} {ec : ExitCode} {m : HostedState}, T.Starts vm →
        X64EntryLive.AbiCall s.arch.profile s.abi art.code T.ver T.cfg vm m.1.1 →
        m.2 = .of vm → X64ProgramSim.StackOk T.ver T.cfg vm →
        entryUnits (X64Adequacy.readRemCu s.abi m.1.1) = true → Sbpf.runFuel T.prog sys fuel vm = .halt ec vmF →
        (∃ k t, 1 ≤ k ∧ StepN host.machine k m t ∧ X64Adequacy.atCleanReturn s.abi t.1.1 ∧
          Reads (X64Adequacy.readExitCode s.abi t.1.1) (X64Adequacy.readRemCu s.abi t.1.1)
            (X64Adequacy.readHaltPc s.abi t.1.1) (X64Adequacy.readRetR0 s.abi t.1.1) ec vmF ∧
          (Fault.Asked ec → Fault.Located T o sys fuel vm (X64Adequacy.readHaltPc s.abi t.1.1) ec vmF) ∧
          (ec = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi vmF.mem t.1.1 ∧ t.2 = .of vmF) ∧
          (ec = .outOfCompute → SyscallsMetered sys → t.2 = .of vmF ∨ ∃ v,
        packedSemantics.runFuel (T.ir o) sys fuel vm = .halt .outOfCompute v ∧
        X64HostOracle.HostSide.of v = .of vmF ∧ X64Safe.CallTrace host.machine (T.ir o) sys vm m t v)) ∨
          (ec = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  obtain ⟨T, h1, h2, h3, h4, bytes, hn⟩ := registries_export hdepth hdepth' hframe hslots hOk
  have fit := (registries_export_x64_size hOk).2
  rw [bytes] at fit
  refine ⟨T, h1, h2, h3, h4, bytes, hn, fit, ?_⟩
  intro s sys hsys host fuel vm vmF ec m hvm call side stack guard hr
  have hm := entered_of_guard (m := m) host call side stack guard
  apply (image_x64_ends T o fit hsys host hvm hm hr).imp_left
  rintro ⟨k, t, hk, run, ret, r, ends⟩
  exact ⟨k, t, hk, run, ret, r, fun hc => by rw [r.haltPc hc.ne_ooc]; exact Fault.locate T o hsys hvm hc hr, ends⟩

#trjitt_verify_axioms registries_x64_ends

#trjitt_verify_axioms Fault.Located.abort
#trjitt_verify_axioms Fault.Located.report
#trjitt_verify_axioms Fault.Report.replay_spec
#trjitt_verify_axioms Fault.projections
#trjitt_verify_axioms Fault.abort_reads
#trjitt_verify_axioms image_x64_faults
#trjitt_verify_axioms image_arm64_faults

#trjitt_verify_axioms Text.quick_run_halt
#trjitt_verify_axioms Fault.origin
#trjitt_verify_axioms Fault.marked
#trjitt_verify_axioms code_x64_oversize
#trjitt_verify_axioms config_x64_oversize
#trjitt_verify_axioms code_x64_size
#trjitt_verify_axioms registries_export_x64_size
#trjitt_verify_axioms entered_of_guard

end Trjitt.ExportsProved
