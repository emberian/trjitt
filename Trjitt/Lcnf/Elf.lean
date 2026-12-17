import Trjitt.Lcnf.LowerToSbpf
import Trjitt.ElfWrite
import Trjitt.MainnetInputs

/-!
# From an LCNF function to the ELF that is deployed

`compileLcnfToSbpf_sound_outcome` is a statement about the `VerifiedProgram`
value the compiler builds. What a validator runs is an ELF file, loaded by
`parseElf` and verified by `verifyProgramWithConfig` under the runtime's
configuration `AgaveConfig.forElf` (the chain `RuntimeCertificate` in
`SolanaLift.Refine.Loaded` uses). This module carries the theorem across that
chain.

* `SameCode p q` holds when `p` and `q` agree on the four fields `stepInsn`
  reads (`insns`, `numSlots`, `version`, `cfg`); `runFuel_congr` shows that
  such programs run identically. `sameCodeB` decides it.
* `compileToElf f` compiles `f`, writes the ELF with `writeElf` (bytecode from
  `encodeProgramText`, no read-only data), runs `parseElf` and
  `verifyProgramWithConfig` on those bytes, and returns `.ok` only when the
  loaded program has the compiler's entry and `sameCodeB` holds against the
  compiler's program. Because the definition performs these checks, the
  theorems below need no proof that every compiler output loads; a function
  whose output does not load gets an error from `compileToElf`.
* `compileToElf_sound`: for `compileToElf f = .ok out`, the bytes `out.elf`
  load to `out.image` and verify to `out.prog`, and every image and program
  trjitt's loader and verifier produce from `out.elf` refine `f`
  (`LcnfRefines`, the conclusion of `compileLcnfToSbpf_sound_outcome`).
* `compileToElf_start` specialises this to the state in which the runtime
  starts a one-argument program (`r1 = 0x400000000`, no frames), and
  `compileToElf_scenario` to `MainnetBench.scenarioVm`, the state that
  `SolanaLift.Refine.start_rel` relates to the runtime model's initial state.

The step count in every run statement is bounded by `fuel * prog.numSlots`, where `fuel`
is the evaluation fuel of the source: each evaluation step runs at most the program's slot
count of instructions. `compileToElf_start` states the on-chain form: with at least that
many compute units the run halts as the outcome says and consumes at most that many
(`runFuel_cu`: a step consumes at most one unit).

Which loader is meant: the proofs are about trjitt's `parseElf`. That the same
bytes satisfy the `solana-sbpf` strict v3 parser is argued in `Trjitt.ElfWrite`
from its source.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### Programs that run identically -/

/-- `p` and `q` agree on every field `stepInsn` reads. `entryPc`, `isLeader`, `blocks` and
    `pcToBlock` are not among them: the interpreter does not consult them. -/
def SameCode (p q : VerifiedProgram) : Prop :=
  p.insns = q.insns ∧ p.numSlots = q.numSlots ∧ p.version = q.version ∧ p.cfg = q.cfg

/-- Decides `SameCode`. -/
def sameCodeB (p q : VerifiedProgram) : Bool :=
  decide (p.insns = q.insns) && decide (p.numSlots = q.numSlots) &&
    decide (p.version = q.version) && decide (p.cfg = q.cfg)

theorem sameCodeB_sound {p q : VerifiedProgram} (h : sameCodeB p q = true) : SameCode p q := by
  simp only [sameCodeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem stepInsn_congr {p q : VerifiedProgram} (h : SameCode p q) (sys : SyscallHandler)
    (st : VmState) : stepInsn p sys st = stepInsn q sys st := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases p; cases q
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- Programs with the same code produce the same run from every state, for every syscall
    handler and fuel. -/
theorem runFuel_congr {p q : VerifiedProgram} (h : SameCode p q) :
    ∀ (sys : SyscallHandler) (n : Nat) (st : VmState), runFuel p sys n st = runFuel q sys n st := by
  intro sys n
  induction n with
  | zero => intro st; rfl
  | succ n ih =>
    intro st
    simp only [runFuel, stepInsn_congr h sys st]
    split <;> simp [ih]

#trjitt_verify_axioms Trjitt.Lcnf.sameCodeB_sound
#trjitt_verify_axioms Trjitt.Lcnf.runFuel_congr

/-! ### What a compiled program does -/

/-- `prog` runs `f`: for every terminating evaluation of `f` (outcome `res`, neither
    `.outOfFuel` nor `.typeError`) there is a step count `steps` such that from every state at
    `prog.entryPc` with no call frames, at least 11 registers, memory `mem0`, the arguments in
    `r1, r2, ...` and at least `steps` compute units, `runFuel prog defaultSyscallHandler` with
    at least `steps` fuel halts with `outcomeExitCode res` in a state `OutcomeMatch` relates to
    `res`: `.ok v mem'` and `.abort code mem'` exit `.ok` with `r0` equal to `v` or `code` and
    memory `mem'`; `.trap c` exits with `c`. The step count is at most
    `fuel * prog.numSlots`. This is the conclusion of `compileLcnfToSbpf_sound_outcome`. -/
def LcnfRefines (f : LcnfFun) (prog : VerifiedProgram) : Prop :=
  ∀ (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal)
    (res : LcnfOutcome),
    evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res →
    res ≠ .outOfFuel → res ≠ .typeError →
    ∃ steps : Nat, steps ≤ fuel * prog.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = prog.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        runFuel prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
        OutcomeMatch res (outcomeExitCode res) st'

theorem compileLcnfToSbpf_refines {f : LcnfFun} {prog : VerifiedProgram}
    (h : compileLcnfToSbpf f = .ok prog) : LcnfRefines f prog :=
  fun fuel argVals mem0 zeroEnv res heval hno hnt =>
    compileLcnfToSbpf_sound_outcome f prog h fuel argVals mem0 zeroEnv res heval hno hnt

/-- Refinement passes to a program with the same code and the same entry. -/
theorem LcnfRefines.of_sameCode {f : LcnfFun} {p q : VerifiedProgram} (hp : LcnfRefines f p)
    (hsame : SameCode q p) (hentry : q.entryPc = p.entryPc) : LcnfRefines f q := by
  intro fuel argVals mem0 zeroEnv res heval hno hnt
  obtain ⟨steps, hle, hrun⟩ := hp fuel argVals mem0 zeroEnv res heval hno hnt
  refine ⟨steps, hsame.2.1 ▸ hle, fun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs => ?_⟩
  rw [runFuel_congr hsame]
  exact hrun sbpfFuel st0 hf hcu (hpc.trans hentry) hfr hsz hmem hargs

/-! ### Compiling to an ELF -/

/-- The output of `compileToElf`: the ELF bytes, what trjitt's loader and verifier return for
    them, and the program the compiler built. -/
structure CompiledElf where
  elf : ByteArray
  image : LoadedElf
  prog : VerifiedProgram
  compiled : VerifiedProgram

/-- Why `compileToElf` returned no ELF. -/
inductive ElfCompileError where
  | compile (e : CompileError)
  | load (e : VerifyError)
  | verify (e : VerifyError)
  /-- The loaded program's entry or code differs from the compiler's program. -/
  | mismatch
  deriving Repr

/-- Compile `f`, write the ELF, and load and verify the written bytes the way the runtime does;
    `.ok` only when the loaded program has the compiler's entry and code. -/
def compileToElf (f : LcnfFun) : Except ElfCompileError CompiledElf :=
  match compileLcnfToSbpf f with
  | .error e => .error (.compile e)
  | .ok compiled =>
    let elf := writeElf compiled.version (encodeProgramText compiled) ByteArray.empty
      compiled.entryPc
    match parseElf elf with
    | .error e => .error (.load e)
    | .ok image =>
      match verifyProgramWithConfig image.version image.text image.entryPc
          (AgaveConfig.forElf image) with
      | .error e => .error (.verify e)
      | .ok prog =>
        if decide (prog.entryPc = compiled.entryPc) && sameCodeB prog compiled then
          .ok { elf, image, prog, compiled }
        else .error .mismatch

/-- What `compileToElf` checked, as equations. -/
theorem compileToElf_spec {f : LcnfFun} {out : CompiledElf} (h : compileToElf f = .ok out) :
    compileLcnfToSbpf f = .ok out.compiled ∧
    out.elf = writeElf out.compiled.version (encodeProgramText out.compiled) ByteArray.empty
      out.compiled.entryPc ∧
    parseElf out.elf = .ok out.image ∧
    verifyProgramWithConfig out.image.version out.image.text out.image.entryPc
      (AgaveConfig.forElf out.image) = .ok out.prog ∧
    out.prog.entryPc = out.compiled.entryPc ∧ SameCode out.prog out.compiled := by
  unfold compileToElf at h
  split at h
  · cases h
  · rename_i compiled hc
    dsimp only at h
    split at h
    · cases h
    · rename_i image hp
      split at h
      · cases h
      · rename_i prog hv
        split at h
        · rename_i hchk
          obtain rfl := (Except.ok.inj h).symm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          exact ⟨hc, rfl, hp, hv, hchk.1, sameCodeB_sound hchk.2⟩
        · cases h

/-- **Soundness of the deployed bytes.** If `compileToElf f = .ok out`, then trjitt's loader
    accepts `out.elf` with image `out.image`, the verifier under the runtime's configuration
    accepts that image with program `out.prog`, and every image and program the loader and
    verifier produce from `out.elf` run `f` in the sense of `LcnfRefines`. The only hypothesis
    is the equation `compileToElf f = .ok out`, which the emitter `trjitt-compile` computes. -/
theorem compileToElf_sound (f : LcnfFun) (out : CompiledElf) (h : compileToElf f = .ok out) :
    parseElf out.elf = .ok out.image ∧
    verifyProgramWithConfig out.image.version out.image.text out.image.entryPc
      (AgaveConfig.forElf out.image) = .ok out.prog ∧
    ∀ (image : LoadedElf) (prog : VerifiedProgram), parseElf out.elf = .ok image →
      verifyProgramWithConfig image.version image.text image.entryPc
        (AgaveConfig.forElf image) = .ok prog →
      LcnfRefines f prog := by
  obtain ⟨hc, -, hp, hv, hentry, hsame⟩ := compileToElf_spec h
  refine ⟨hp, hv, fun image prog hp' hv' => ?_⟩
  have himg : image = out.image := Except.ok.inj (hp'.symm.trans hp)
  subst himg
  have hprog : prog = out.prog := Except.ok.inj (hv'.symm.trans hv)
  subst hprog
  exact (compileLcnfToSbpf_refines hc).of_sameCode hsame hentry

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_sound

/-! ### Compute units -/

/-- The compute units held by the state a step outcome carries. -/
def _root_.Trjitt.Sbpf.StepOutcome.cu : StepOutcome → Int64
  | .cont st => st.cu
  | .halt _ st => st.cu

theorem int64_toInt_sub_one {c : Int64} (h : ¬ c ≤ 0) : (c - 1).toInt = c.toInt - 1 := by
  have h0 : (0 : Int) < c.toInt := by
    have := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp h); simpa using this
  have hlt := c.toInt_lt
  have hle := c.le_toInt
  rw [Int64.toInt_sub]
  have h1 : (1 : Int64).toInt = 1 := rfl
  rw [h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- One step with the default syscall handler consumes at most one compute unit. -/
theorem stepInsn_cu (prog : VerifiedProgram) (st : VmState) :
    st.cu.toInt - 1 ≤ (stepInsn prog defaultSyscallHandler st).cu.toInt := by
  unfold stepInsn
  by_cases h0 : st.cu ≤ 0
  · simp [h0, StepOutcome.cu]; omega
  have hs := int64_toInt_sub_one h0
  simp only [h0, ite_false]
  split
  · simp [StepOutcome.cu, hs]
  · split
    · simp [StepOutcome.cu, hs]
    · rename_i insn _
      cases insn <;> simp only [] <;> (repeat' split) <;>
        (try simp [StepOutcome.cu, VmState.setReg, hs]; done)
      all_goals
        rename_i heq
        simp only [defaultSyscallHandler, StepOutcome.halt.injEq, reduceCtorEq] at heq
        try (obtain ⟨-, rfl⟩ := heq; simp [StepOutcome.cu, hs])

/-- A run with fuel `n` and the default syscall handler consumes at most `n` compute units. -/
theorem runFuel_cu (prog : VerifiedProgram) :
    ∀ (n : Nat) (st : VmState),
      st.cu.toInt - n ≤ (runFuel prog defaultSyscallHandler n st).cu.toInt
  | 0, st => by simp [runFuel, StepOutcome.cu]
  | n + 1, st => by
    have h1 := stepInsn_cu prog st
    simp only [runFuel]
    split
    · rename_i c st' heq
      rw [heq] at h1; simp only [StepOutcome.cu] at h1 ⊢; omega
    · rename_i st' heq
      rw [heq] at h1; simp only [StepOutcome.cu] at h1
      have := runFuel_cu prog n st'
      omega

/-- More fuel does not change a run that halted. -/
theorem runFuel_halt_mono (prog : VerifiedProgram) (sys : SyscallHandler) :
    ∀ (n : Nat) (st : VmState) (c : ExitCode) (st' : VmState),
      runFuel prog sys n st = .halt c st' → c ≠ .outOfCompute →
      ∀ m, n ≤ m → runFuel prog sys m st = .halt c st'
  | 0, st, c, st', h, hc, _, _ => by simp [runFuel] at h; exact absurd h.1.symm hc
  | n + 1, st, c, st', h, hc, m, hm => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [runFuel] at h ⊢
    split at h
    · exact h
    · exact runFuel_halt_mono prog sys n _ c st' h hc m (by omega)

#trjitt_verify_axioms Trjitt.Lcnf.runFuel_cu
#trjitt_verify_axioms Trjitt.Lcnf.runFuel_halt_mono

/-- The evaluator never reports running out of compute units: its traps are division and
    memory faults, and running out of fuel is `.outOfFuel`. -/
theorem evalLcnf_ne_trap_outOfCompute :
    ∀ (fuel : Nat) (env : LcnfEnv) (jps : LcnfJpEnv) (code : LcnfCode),
      evalLcnf fuel env jps code ≠ .trap .outOfCompute
  | 0, _, _, _ => by simp [evalLcnf]
  | fuel + 1, env, jps, code => by
    have ih := evalLcnf_ne_trap_outOfCompute fuel
    intro h
    unfold evalLcnf at h
    cases code <;> simp only at h <;> (repeat' split at h) <;> simp_all

theorem evalLcnfFunWithGhost_ne_trap_outOfCompute (fuel : Nat) (f : LcnfFun)
    (argVals : List UInt64) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) :
    evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv ≠ .trap .outOfCompute := by
  unfold evalLcnfFunWithGhost
  split
  · simp
  · exact evalLcnf_ne_trap_outOfCompute _ _ _ _

/-! ### The state the runtime starts a program in -/

/-- **A one-argument function from the runtime's start state.** The runtime calls a program
    with `r1 = 0x400000000` (the address of the serialized input), no call frames and the
    input in guest memory. If `compileToElf f = .ok out` and `f` applied to `0x400000000` and
    `mem0` evaluates with `fuel` to `res` (not `.outOfFuel` or `.typeError`), let
    `B = fuel * out.prog.numSlots`. From every state at `out.prog.entryPc` with no frames, 11
    registers, `r1 = 0x400000000`, memory `mem0` and at least `B` compute units, the run with
    any fuel from `B` on halts as `res` says, having consumed at most `B` compute units:
    `.ok v mem'` and `.abort code mem'` exit `.ok` with `r0` equal to `v` or `code` and memory
    `mem'` (on Solana a nonzero `r0` is the program's error code), and `.trap c` exits with
    `c`. The hypotheses on `st0` are the facts about the start state `MainnetBench.scenarioVm`
    provides (`compileToElf_scenario`). -/
theorem compileToElf_start (f : LcnfFun) (out : CompiledElf) (h : compileToElf f = .ok out)
    (fuel : Nat) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000] mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) (st0 : VmState)
    (hpc : st0.pc = out.prog.entryPc) (hfr : st0.frames = #[]) (hsz : 11 ≤ st0.regs.size)
    (hr1 : st0.getReg 1 = 0x400000000) (hmem : st0.mem = mem0)
    (hcu : ((fuel * out.prog.numSlots : Nat) : Int) ≤ st0.cu.toInt)
    (sbpfFuel : Nat) (hfuel : fuel * out.prog.numSlots ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
      OutcomeMatch res (outcomeExitCode res) st' ∧
      st0.cu.toInt - (fuel * out.prog.numSlots : Nat) ≤ st'.cu.toInt := by
  obtain ⟨hp, hv, hrefine⟩ := compileToElf_sound f out h
  obtain ⟨steps, hle, hrun⟩ := hrefine out.image out.prog hp hv fuel [0x400000000] mem0 zeroEnv
    res heval hno hnt
  have hargs : ∀ i (hi : i < [(0x400000000 : UInt64)].length),
      st0.getReg (UInt8.ofNat (1 + i)) = [(0x400000000 : UInt64)][i] := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact hr1
  obtain ⟨st', hrunB, hmatch⟩ :=
    hrun (fuel * out.prog.numSlots) st0 hle (by omega) hpc hfr hsz hmem hargs
  have hcuB := runFuel_cu out.prog (fuel * out.prog.numSlots) st0
  rw [hrunB] at hcuB
  have hnotOoc : outcomeExitCode res ≠ .outOfCompute := by
    have hne := evalLcnfFunWithGhost_ne_trap_outOfCompute fuel f [0x400000000] mem0 zeroEnv
    rw [heval] at hne
    cases res with
    | trap c => simp only [outcomeExitCode]; intro hc; subst hc; exact hne rfl
    | _ => simp [outcomeExitCode]
  exact ⟨st', runFuel_halt_mono _ _ _ _ _ _ hrunB hnotOoc sbpfFuel hfuel, hmatch,
    by simpa [StepOutcome.cu] using hcuB⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_start

/-- `compileToElf_start` at `MainnetBench.scenarioVm out.image out.prog input cu r2`: the
    state `SolanaLift.Refine.start_rel` relates to the runtime model's initial state, with
    serialized input `input`, `cu` compute units and `r2` the instruction-data address. The
    memory `f` is evaluated on is that state's memory: the read-only data, a zero stack and
    heap, and `input` at `0x400000000`. -/
theorem compileToElf_scenario (f : LcnfFun) (out : CompiledElf) (h : compileToElf f = .ok out)
    (input : ByteArray) (cu : Int64) (r2 : UInt64)
    (fuel : Nat) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000]
      (MainnetBench.scenarioVm out.image out.prog input cu r2).mem zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError)
    (hcu : ((fuel * out.prog.numSlots : Nat) : Int) ≤ cu.toInt)
    (sbpfFuel : Nat) (hfuel : fuel * out.prog.numSlots ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel
          (MainnetBench.scenarioVm out.image out.prog input cu r2) =
        .halt (outcomeExitCode res) st' ∧
      OutcomeMatch res (outcomeExitCode res) st' ∧
      cu.toInt - (fuel * out.prog.numSlots : Nat) ≤ st'.cu.toInt :=
  compileToElf_start f out h fuel _ zeroEnv res heval hno hnt _ rfl rfl
    (by simp [MainnetBench.scenarioVm]) rfl rfl hcu sbpfFuel hfuel

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_scenario

end Trjitt.Lcnf
