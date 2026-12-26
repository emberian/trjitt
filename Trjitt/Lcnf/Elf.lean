import Trjitt.Lcnf.LinearExec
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
* `compileToElf f rodata` compiles `f`, writes the ELF with `writeElf` (bytecode from
  `encodeProgramText`, read-only data `rodata`, which a program reads at the addresses from `0` on), runs `parseElf` and
  `verifyProgramWithConfig` on those bytes, and returns `.ok` only when the
  loaded program has the compiler's entry, `sameCodeB` holds against the
  compiler's program and the loaded read-only data is `rodata`. Because the definition performs these checks, the
  theorems below need no proof that every compiler output loads; a function
  whose output does not load gets an error from `compileToElf`.
* `compileToElf_sound`: for `compileToElf f rodata = .ok out`, the bytes `out.elf`
  load to `out.image` and verify to `out.prog`, and every image and program
  trjitt's loader and verifier produce from `out.elf` refine `f`
  (`LcnfRefines`, the conclusion of `compileLcnfToSbpf_sound_outcome`).
* `compileToElf_start` specialises this to the state in which the runtime
  starts a one-argument program (`r1 = 0x400000000`, no frames), and
  `compileToElf_scenario` to `MainnetBench.scenarioVm`, the state that
  `SolanaLift.Refine.start_rel` relates to the runtime model's initial state.

The step count in every run statement is bounded by `(fuel + 1) * prog.numSlots`, where `fuel`
is the evaluation fuel of the source: each evaluation step runs at most the program's slot
count of instructions, and so do the parameter moves at entry. `compileToElf_start` states the on-chain form: with at least that
many compute units the run halts as the outcome says and consumes at most that many
(`runFuel_cu`: a step consumes at most one unit). When the compiled program's control-flow
graph has no cycle, `stepBound` computes a tighter bound, the longest path from the entry,
and `compileToElf_start_stepBound` states the run with it.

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
    `prog.entryPc` with no call frames, at least 11 registers, the stack the program needs
    (`FrameReady`), memory `mem0` outside the `frameWords f` words it keeps in the frame, the
    arguments in `r1, r2, ...` and at least `steps` compute units, `runFuel prog defaultSyscallHandler` with
    at least `steps` fuel halts with `outcomeExitCode res` in a state `OutcomeMatch` relates to
    `res`: `.ok v mem'` and `.abort code mem'` exit `.ok` with `r0` equal to `v` or `code` and
    memory `mem'` outside these words; `.trap c` exits with `c` (an access fault only for a program
    without such words, `AccessOk`). The step count is at most `(fuel + 1) * prog.numSlots`. This is the conclusion of `compileLcnfToSbpf_sound_outcome`. -/
def LcnfRefines (f : LcnfFun) (prog : VerifiedProgram) : Prop :=
  ∀ (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal)
    (res : LcnfOutcome),
    evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res →
    res ≠ .outOfFuel → res ≠ .typeError → AccessOk (frameWords f) res →
    ∃ steps : Nat, steps ≤ (fuel + 1) * prog.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = prog.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      FrameReady (frameWords f) st0 →
      frameMask (frameWords f) st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        runFuel prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
        OutcomeMatch (frameWords f) res (outcomeExitCode res) st'

theorem compileLcnfToSbpf_refines {f : LcnfFun} {prog : VerifiedProgram}
    (h : compileLcnfToSbpf f = .ok prog) : LcnfRefines f prog :=
  fun fuel argVals mem0 zeroEnv res heval hno hnt hav =>
    compileLcnfToSbpf_sound_outcome f prog h fuel argVals mem0 zeroEnv res heval hno hnt hav

/-- Refinement passes to a program with the same code and the same entry. -/
theorem LcnfRefines.of_sameCode {f : LcnfFun} {p q : VerifiedProgram} (hp : LcnfRefines f p)
    (hsame : SameCode q p) (hentry : q.entryPc = p.entryPc) : LcnfRefines f q := by
  intro fuel argVals mem0 zeroEnv res heval hno hnt hav
  obtain ⟨steps, hle, hrun⟩ := hp fuel argVals mem0 zeroEnv res heval hno hnt hav
  refine ⟨steps, hsame.2.1 ▸ hle, fun sbpfFuel st0 hf hcu hpc hfr hsz hrdy hmem hargs => ?_⟩
  rw [runFuel_congr hsame]
  exact hrun sbpfFuel st0 hf hcu (hpc.trans hentry) hfr hsz hrdy hmem hargs

/-- A program the compiler returns has at most 32767 slots (the compiler refuses a larger one,
    so that every branch offset fits 16 bits). -/
theorem compileLcnfToSbpf_numSlots {f : LcnfFun} {prog : VerifiedProgram}
    (h : compileLcnfToSbpf f = .ok prog) : prog.numSlots ≤ 32767 := by
  obtain ⟨pl, code, -, -, hwith, rfl⟩ := compileLcnfToSbpf_spec h
  show (flattenInsns code).size ≤ 32767
  rw [flattenInsns_size]
  exact (compileWith_spec hwith).2.2.1

/-! ### Compiling to an ELF -/

/-- The output of `compileToElf`: the ELF bytes, what trjitt's loader and verifier return for
    them, and the program the compiler built. -/
structure CompiledElf where
  elf : ByteArray
  image : LoadedElf
  prog : VerifiedProgram
  compiled : VerifiedProgram
  frameWords : Nat

/-- Why `compileToElf` returned no ELF. -/
inductive ElfCompileError where
  | compile (e : CompileError)
  | load (e : VerifyError)
  | verify (e : VerifyError)
  /-- The loaded program's entry, code or read-only data differs from what was written. -/
  | mismatch
  deriving Repr

/-- Compile `f`, write the ELF with the read-only data `rodata`, and load and verify the written bytes the way the runtime does;
    `.ok` only when the loaded program has the compiler's entry and code and the image that
    read-only data, below the stack. -/
def compileToElf (f : LcnfFun) (rodata : ByteArray := ByteArray.empty) : Except ElfCompileError CompiledElf :=
  match compileAlloc f with
  | .error e => .error (.compile e)
  | .ok (plan, code) =>
    let compiled := buildVerifiedProgram code
    let elf := writeElf compiled.version (encodeProgramText compiled) rodata
      compiled.entryPc
    match parseElf elf with
    | .error e => .error (.load e)
    | .ok image =>
      match verifyProgramWithConfig image.version image.text image.entryPc
          (AgaveConfig.forElf image) with
      | .error e => .error (.verify e)
      | .ok prog =>
        if decide (prog.entryPc = compiled.entryPc) && sameCodeB prog compiled &&
            decide (image.rodata.data = rodata.data) && decide (rodata.size ≤ 0x200000000) then
          .ok { elf, image, prog, compiled, frameWords := plan.frame }
        else .error .mismatch

/-- What `compileToElf` checked, as equations. -/
theorem compileToElf_spec {f : LcnfFun} {rodata : ByteArray} {out : CompiledElf}
    (h : compileToElf f rodata = .ok out) :
    compileLcnfToSbpf f = .ok out.compiled ∧
    out.elf = writeElf out.compiled.version (encodeProgramText out.compiled) rodata
      out.compiled.entryPc ∧
    parseElf out.elf = .ok out.image ∧
    verifyProgramWithConfig out.image.version out.image.text out.image.entryPc
      (AgaveConfig.forElf out.image) = .ok out.prog ∧
    out.prog.entryPc = out.compiled.entryPc ∧ SameCode out.prog out.compiled ∧
    out.image.rodata = rodata ∧ rodata.size ≤ 0x200000000 := by
  unfold compileToElf at h
  split at h
  · cases h
  · rename_i plan code ha
    have hc : compileLcnfToSbpf f = .ok (buildVerifiedProgram code) := by
      rw [compileLcnfToSbpf, ha]
      rfl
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
          exact ⟨hc, rfl, hp, hv, hchk.1.1.1, sameCodeB_sound hchk.1.1.2, ByteArray.ext hchk.1.2, hchk.2⟩
        · cases h

/-- The allocation returned with the bytes is the one used in the run theorem. -/
theorem compileToElf_frameWords {f : LcnfFun} {rodata : ByteArray} {out : CompiledElf}
    (h : compileToElf f rodata = .ok out) : out.frameWords = frameWords f := by
  unfold compileToElf at h
  split at h
  · cases h
  · rename_i plan code ha
    rw [frameWords, ha]
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_frameWords

/-- **Soundness of the deployed bytes.** If `compileToElf f rodata = .ok out`, then trjitt's loader
    accepts `out.elf` with image `out.image`, the verifier under the runtime's configuration
    accepts that image with program `out.prog`, and every image and program the loader and
    verifier produce from `out.elf` run `f` in the sense of `LcnfRefines`. The only hypothesis
    is the equation `compileToElf f rodata = .ok out`, which the emitter `trjitt-compile` computes. -/
theorem compileToElf_sound (f : LcnfFun) {rodata : ByteArray} (out : CompiledElf)
    (h : compileToElf f rodata = .ok out) :
    parseElf out.elf = .ok out.image ∧
    verifyProgramWithConfig out.image.version out.image.text out.image.entryPc
      (AgaveConfig.forElf out.image) = .ok out.prog ∧
    ∀ (image : LoadedElf) (prog : VerifiedProgram), parseElf out.elf = .ok image →
      verifyProgramWithConfig image.version image.text image.entryPc
        (AgaveConfig.forElf image) = .ok prog →
      LcnfRefines f prog := by
  obtain ⟨hc, -, hp, hv, hentry, hsame, -⟩ := compileToElf_spec h
  refine ⟨hp, hv, fun image prog hp' hv' => ?_⟩
  have himg : image = out.image := Except.ok.inj (hp'.symm.trans hp)
  subst himg
  have hprog : prog = out.prog := Except.ok.inj (hv'.symm.trans hv)
  subst hprog
  exact (compileLcnfToSbpf_refines hc).of_sameCode hsame hentry

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_sound

/-- The program loaded from a compiled ELF has at most 32767 slots. -/
theorem compileToElf_numSlots {f : LcnfFun} {rodata : ByteArray} {out : CompiledElf}
    (h : compileToElf f rodata = .ok out) :
    out.prog.numSlots ≤ 32767 := by
  obtain ⟨hc, -, -, -, -, hsame, -⟩ := compileToElf_spec h
  rw [hsame.2.1]
  exact compileLcnfToSbpf_numSlots hc

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_numSlots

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
    input in guest memory. If `compileToElf f rodata = .ok out` and `f` applied to `0x400000000` and
    `mem0` evaluates with `fuel` to `res` (not `.outOfFuel` or `.typeError`), let
    `B = (fuel + 1) * out.prog.numSlots`. From every state at `out.prog.entryPc` with no frames, 11
    registers, `r1 = 0x400000000`, the stack the program needs, memory `mem0` outside the words it
    keeps in the frame and at least `B` compute units, the run with
    any fuel from `B` on halts as `res` says, having consumed at most `B` compute units:
    `.ok v mem'` and `.abort code mem'` exit `.ok` with `r0` equal to `v` or `code` and memory
    `mem'` (on Solana a nonzero `r0` is the program's error code), and `.trap c` exits with
    `c`. The hypotheses on `st0` are the facts about the start state `MainnetBench.scenarioVm`
    provides (`compileToElf_scenario`). -/
theorem compileToElf_start (f : LcnfFun) {rodata : ByteArray} (out : CompiledElf)
    (h : compileToElf f rodata = .ok out)
    (fuel : Nat) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000] mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) (hav : AccessOk (frameWords f) res)
    (st0 : VmState)
    (hpc : st0.pc = out.prog.entryPc) (hfr : st0.frames = #[]) (hsz : 11 ≤ st0.regs.size)
    (hr1 : st0.getReg 1 = 0x400000000) (hrdy : FrameReady (frameWords f) st0)
    (hmem : frameMask (frameWords f) st0.mem = mem0)
    (hcu : (((fuel + 1) * out.prog.numSlots : Nat) : Int) ≤ st0.cu.toInt)
    (sbpfFuel : Nat) (hfuel : (fuel + 1) * out.prog.numSlots ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
      OutcomeMatch (frameWords f) res (outcomeExitCode res) st' ∧
      st0.cu.toInt - ((fuel + 1) * out.prog.numSlots : Nat) ≤ st'.cu.toInt := by
  obtain ⟨hp, hv, hrefine⟩ := compileToElf_sound f out h
  obtain ⟨steps, hle, hrun⟩ := hrefine out.image out.prog hp hv fuel [0x400000000] mem0 zeroEnv
    res heval hno hnt hav
  have hargs : ∀ i (hi : i < [(0x400000000 : UInt64)].length),
      st0.getReg (UInt8.ofNat (1 + i)) = [(0x400000000 : UInt64)][i] := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact hr1
  obtain ⟨st', hrunB, hmatch⟩ :=
    hrun ((fuel + 1) * out.prog.numSlots) st0 hle (by omega) hpc hfr hsz hrdy hmem hargs
  have hcuB := runFuel_cu out.prog ((fuel + 1) * out.prog.numSlots) st0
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

private theorem verifyProgramWithConfig_version {ver : Version} {text : ByteArray} {entry : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : prog.version = ver := by
  unfold verifyProgramWithConfig at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat (split at h; · cases h)
  cases h
  rfl

/-- The start state has the stack a compiled program needs: the read-only data ends below it, heap and
    input start above it. -/
theorem frameReady_scenario {f : LcnfFun} {rodata : ByteArray} {out : CompiledElf}
    (h : compileToElf f rodata = .ok out) (input : ByteArray) (cu : Int64) (r2 : UInt64) (k : Nat) :
    FrameReady k (MainnetBench.scenarioVm out.image out.prog input cu r2) := by
  obtain ⟨hc, -, -, hv, -, hsame, hro, hsz⟩ := compileToElf_spec h
  obtain ⟨pl, code, -, -, -, hcode⟩ := compileLcnfToSbpf_spec hc
  have hver : out.image.version = .v3 := by
    have h1 : out.prog.version = .v3 := by rw [hsame.2.2.1, hcode]; rfl
    rw [← h1]
    exact (verifyProgramWithConfig_version hv).symm
  have h2 : (0x200000000 : UInt64).toNat = 0x200000000 := by decide
  have h3 : (0x300000000 : UInt64).toNat = 0x300000000 := by decide
  have h4 : (0x400000000 : UInt64).toNat = 0x400000000 := by decide
  have hstack : 4096 ≤ (MainnetBench.scenarioVm out.image out.prog input cu r2).mem.stack.data.size ∧
      (MainnetBench.scenarioVm out.image out.prog input cu r2).mem.stack.data.size ≤ 0x100000000 := by
    show 4096 ≤ (Sbpf.zeroByteArray _).size ∧ (Sbpf.zeroByteArray _).size ≤ _
    rw [Sbpf.zeroByteArray, ElfReloc.zeroByteArray_size]
    split
    · omega
    · split <;> omega
  refine .inr ⟨⟨rfl, hstack.1, rfl, .of_le ?_, .of_le ?_, .of_ge ?_, fun i hi => ?_⟩, ?_⟩
  · show (0x200000000 : UInt64).toNat + _ ≤ (0x400000000 : UInt64).toNat
    omega
  · show (0x200000000 : UInt64).toNat + _ ≤ (0x300000000 : UInt64).toNat
    omega
  · show (if out.image.version.lowerRodataVaddr then (0 : UInt64) else out.image.rodataVaddr).toNat +
      out.image.rodata.size ≤ (0x200000000 : UInt64).toNat
    rw [hver, hro, h2]
    show (0 : UInt64).toNat + rodata.size ≤ 0x200000000
    simpa using hsz
  · exact absurd hi (Nat.not_lt_zero i)
  · show (if out.image.version.manualStackFrameBump then _ else (0x200000000 + 4096 : UInt64)) = entryFp
    rw [hver]
    rfl

#trjitt_verify_axioms Trjitt.Lcnf.frameReady_scenario

/-- `compileToElf_start` at `MainnetBench.scenarioVm out.image out.prog input cu r2`: the
    state `SolanaLift.Refine.start_rel` relates to the runtime model's initial state, with
    serialized input `input`, `cu` compute units and `r2` the instruction-data address. The
    memory `f` is evaluated on is that state's memory: `rodata` from address `0` on, a zero stack
    (without the words the program keeps there) and heap, and `input` at `0x400000000`. -/
theorem compileToElf_scenario (f : LcnfFun) {rodata : ByteArray} (out : CompiledElf)
    (h : compileToElf f rodata = .ok out)
    (input : ByteArray) (cu : Int64) (r2 : UInt64)
    (fuel : Nat) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000]
      (frameMask (frameWords f) (MainnetBench.scenarioVm out.image out.prog input cu r2).mem)
      zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) (hav : AccessOk (frameWords f) res)
    (hcu : (((fuel + 1) * out.prog.numSlots : Nat) : Int) ≤ cu.toInt)
    (sbpfFuel : Nat) (hfuel : (fuel + 1) * out.prog.numSlots ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel
          (MainnetBench.scenarioVm out.image out.prog input cu r2) =
        .halt (outcomeExitCode res) st' ∧
      OutcomeMatch (frameWords f) res (outcomeExitCode res) st' ∧
      cu.toInt - ((fuel + 1) * out.prog.numSlots : Nat) ≤ st'.cu.toInt :=
  compileToElf_start f out h fuel _ zeroEnv res heval hno hnt hav _ rfl rfl
    (by simp [MainnetBench.scenarioVm]) rfl (frameReady_scenario h input cu r2 _) rfl hcu sbpfFuel hfuel

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_scenario

/-! ### A step bound from the control-flow graph

`compileToElf_start` bounds the run by `(fuel + 1) * numSlots`. When the compiled program's
control-flow graph has no cycle (the compiler emits backward jumps only for `jpLoop` and for
jumps to join points, which are never jumped to twice), a run from a state with no frames
visits each instruction at most once, and the longest path from the entry bounds it.
`stepBound` computes that path length and checks a ranking that certifies it;
`compileToElf_start_stepBound` states the run with that bound. -/

/-- Whether an instruction pushes a call frame. -/
def isCallInsn : Insn → Bool
  | .callImm _ | .callReg _ => true
  | _ => false

/-- The instructions a run with no call frames can go to after the instruction at `pc`
    (empty when it always halts). -/
def succPcs (pc : Nat) : Insn → List Nat
  | .exit | .callSyscall _ => []
  | .ja off => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    [jumpTargetPc pc off, pc + 1]
  | insn => [pc + insn.slots]

/-- `rank` decreases along every edge of the control-flow graph, every edge stays inside the
    program, and there are no calls. -/
def rankOkB (prog : VerifiedProgram) (rank : Array Nat) : Bool :=
  (List.range prog.numSlots).all fun pc =>
    match prog.insns[pc]! with
    | none => true
    | some insn =>
      !isCallInsn insn &&
        (succPcs pc insn).all fun s => decide (s < prog.numSlots) && decide (rank[s]! < rank[pc]!)

/-- Compute longest paths in reverse topological order. A forward-only program
    needs just a backwards pass. For an earlier successor, defer the slot until
    all its successors are ready. Each deferred edge is visited once more.
    Cyclic components stay unresolved and fail the independent `rankOkB` check. -/
def computeRanks (prog : VerifiedProgram) : Array Nat := Id.run do
  let n := prog.numSlots
  let mut rank := Array.replicate n 0
  let mut pending := Array.replicate n 0
  let mut preds : Array (List Nat) := Array.replicate n []
  let mut ready : List Nat := []
  for i in [:n] do
    let pc := n - 1 - i
    if let some insn := prog.insns[pc]! then
      for s in succPcs pc insn do
        if s >= n then continue -- rejected by rankOkB
        if pc < s && pending[s]! == 0 then
          rank := rank.set! pc (max rank[pc]! (rank[s]! + 1))
        else
          pending := pending.set! pc (pending[pc]! + 1)
          preds := preds.modify s (pc :: ·)
    if pending[pc]! == 0 && !preds[pc]!.isEmpty then ready := pc :: ready
  for _ in [:n] do
    let s :: rest := ready | break
    ready := rest
    for pc in preds[s]! do
      rank := rank.set! pc (max rank[pc]! (rank[s]! + 1))
      pending := pending.set! pc (pending[pc]! - 1)
      if pending[pc]! == 0 then ready := pc :: ready
  return rank

/-- The number of instructions a run from the entry with no call frames executes at most, when
    the control-flow graph has no cycle: the longest path from the entry plus its final
    instruction. `none` when the ranking check fails. -/
def stepBound (prog : VerifiedProgram) : Option Nat :=
  let rank := computeRanks prog
  if decide (prog.entryPc < prog.numSlots) && rankOkB prog rank then
    some (rank[prog.entryPc]! + 1)
  else none

/-- A continuing step of a non-call instruction with no call frames keeps the frames empty
    and goes to one of `succPcs`. -/
theorem stepInsn_cont_succ (prog : VerifiedProgram) (st st' : VmState) (insn : Insn)
    (hfr : st.frames = #[]) (hpc : st.pc < prog.numSlots)
    (hins : prog.insns[st.pc]! = some insn) (hnc : isCallInsn insn = false)
    (h : stepInsn prog defaultSyscallHandler st = .cont st') :
    st'.frames = #[] ∧ st'.pc ∈ succPcs st.pc insn := by
  unfold stepInsn at h
  by_cases h0 : st.cu ≤ 0
  · simp [h0] at h
  have hpc' : ¬ prog.numSlots ≤ st.pc := by omega
  simp only [h0, ite_false, hpc', hins] at h
  cases insn <;> simp only [isCallInsn, Bool.true_eq_false] at hnc <;>
    simp only [defaultSyscallHandler] at h <;> (repeat' split at h) <;>
    first
    | (cases h; simp [succPcs, VmState.setReg, hfr, Insn.slots]; done)
    | simp_all

/-- With a ranking, a run with no frames from slot `pc` halts by a step within
    `rank[pc] + 1` steps: every fuel from there gives the same result. -/
theorem runFuel_rank (prog : VerifiedProgram) (rank : Array Nat) (hok : rankOkB prog rank = true) :
    ∀ (n : Nat) (st : VmState), st.frames = #[] → st.pc < prog.numSlots → rank[st.pc]! < n →
      ∃ c s, ∀ m, n ≤ m → runFuel prog defaultSyscallHandler m st = .halt c s
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, st, hfr, hpc, hr => by
    cases hstep : stepInsn prog defaultSyscallHandler st with
    | halt c s =>
      refine ⟨c, s, fun m hm => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp [runFuel, hstep]
    | cont st' =>
      have hpcOk := List.all_eq_true.mp hok st.pc (List.mem_range.mpr hpc)
      cases hins : prog.insns[st.pc]! with
      | none =>
        exfalso
        unfold stepInsn at hstep
        by_cases h0 : st.cu ≤ 0
        · simp [h0] at hstep
        · have hpc' : ¬ prog.numSlots ≤ st.pc := by omega
          simp [h0, hpc', hins] at hstep
      | some insn =>
        simp only [hins, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
          decide_eq_true_eq] at hpcOk
        obtain ⟨hnc, hsucc⟩ := hpcOk
        obtain ⟨hfr', hmem⟩ := stepInsn_cont_succ prog st st' insn hfr hpc hins hnc hstep
        obtain ⟨hlt, hrk⟩ := hsucc _ hmem
        obtain ⟨c, s, hrun⟩ := runFuel_rank prog rank hok n st' hfr' hlt (by omega)
        refine ⟨c, s, fun m hm => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [runFuel, hstep]
        exact hrun m (by omega)

/-- The state a step outcome carries, with its compute units replaced. -/
def _root_.Trjitt.Sbpf.StepOutcome.setCu (c : Int64) : StepOutcome → StepOutcome
  | .cont st => .cont { st with cu := c }
  | .halt e st => .halt e { st with cu := c }

/-- A step depends on the compute units only through whether they are positive and the one
    it consumes. -/
theorem stepInsn_cu_shift (prog : VerifiedProgram) (st : VmState) (c : Int64)
    (h1 : ¬ st.cu ≤ 0) (h2 : ¬ c ≤ 0) :
    stepInsn prog defaultSyscallHandler { st with cu := c } =
      (stepInsn prog defaultSyscallHandler st).setCu (c - 1) := by
  unfold stepInsn
  simp only [h1, h2, ite_false]
  split
  · simp [StepOutcome.setCu]
  · split
    · simp [StepOutcome.setCu]
    · rename_i insn _
      cases insn <;> simp only [defaultSyscallHandler] <;> (repeat' split) <;>
        simp_all [StepOutcome.setCu, VmState.setReg, VmState.getReg]
      all_goals
        rename_i h3 h2 h1 h0
        first | omega | exact absurd h0 (UInt64.not_lt.mpr h2)

/-- Two runs from states that differ only in compute units, each holding at least the fuel,
    differ only in compute units. -/
theorem runFuel_cu_shift (prog : VerifiedProgram) :
    ∀ (n : Nat) (st : VmState) (c : Int64), (n : Int) ≤ st.cu.toInt → (n : Int) ≤ c.toInt →
      (runFuel prog defaultSyscallHandler n { st with cu := c }).setCu 0 =
        (runFuel prog defaultSyscallHandler n st).setCu 0
  | 0, st, c, _, _ => by simp [runFuel, StepOutcome.setCu]
  | n + 1, st, c, h1, h2 => by
    have hp1 : ¬ st.cu ≤ 0 := fun h => by
      have := Int64.le_iff_toInt_le.mp h; simp at this; omega
    have hp2 : ¬ c ≤ 0 := fun h => by
      have := Int64.le_iff_toInt_le.mp h; simp at this; omega
    have hcu := stepInsn_cu prog st
    simp only [runFuel, stepInsn_cu_shift prog st c hp1 hp2]
    cases hs : stepInsn prog defaultSyscallHandler st with
    | halt e s => simp [StepOutcome.setCu]
    | cont s =>
      rw [hs] at hcu
      simp only [StepOutcome.setCu, StepOutcome.cu] at hcu ⊢
      exact runFuel_cu_shift prog n s (c - 1) (by omega)
        (by rw [int64_toInt_sub_one hp2]; omega)

theorem OutcomeMatch.of_setCu {k : Nat} {res : LcnfOutcome} {code : ExitCode} {s t : VmState}
    (h : { s with cu := 0 } = { t with cu := 0 }) (hm : OutcomeMatch k res code s) :
    OutcomeMatch k res code t := by
  have hregs : s.regs = t.regs := by simpa using congrArg VmState.regs h
  have hmem : s.mem = t.mem := by simpa using congrArg VmState.mem h
  cases res <;> simp_all [OutcomeMatch, VmState.getReg]

#trjitt_verify_axioms Trjitt.Lcnf.runFuel_rank
#trjitt_verify_axioms Trjitt.Lcnf.runFuel_cu_shift

/-- **The run of the deployed program within `stepBound` compute units.** As
    `compileToElf_start`, with the bound `B` that `stepBound out.prog` computes from the
    control-flow graph in place of `(fuel + 1) * out.prog.numSlots`: from every start state with at
    least `B` compute units, the run with any fuel from `B` halts as `res` says, having
    consumed at most `B` units. `hcap : (fuel + 1) * out.prog.numSlots < 2 ^ 63` is arithmetic on
    the source fuel and the program size, discharged by the caller (it lets the proof compare
    the run with one that has `2 ^ 63 - 1` compute units). -/
theorem compileToElf_start_stepBound (f : LcnfFun) {rodata : ByteArray} (out : CompiledElf)
    (h : compileToElf f rodata = .ok out) (B : Nat) (hB : stepBound out.prog = some B)
    (fuel : Nat) (hcap : (fuel + 1) * out.prog.numSlots < 2 ^ 63)
    (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000] mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) (hav : AccessOk (frameWords f) res)
    (st0 : VmState)
    (hpc : st0.pc = out.prog.entryPc) (hfr : st0.frames = #[]) (hsz : 11 ≤ st0.regs.size)
    (hr1 : st0.getReg 1 = 0x400000000) (hrdy : FrameReady (frameWords f) st0)
    (hmem : frameMask (frameWords f) st0.mem = mem0)
    (hcu : (B : Int) ≤ st0.cu.toInt) (sbpfFuel : Nat) (hfuel : B ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
      OutcomeMatch (frameWords f) res (outcomeExitCode res) st' ∧
      st0.cu.toInt - B ≤ st'.cu.toInt := by
  unfold stepBound at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  split at hB
  · rename_i hchk
    obtain ⟨hentry, hok⟩ := hchk
    obtain rfl := (Option.some.inj hB).symm
    obtain ⟨hp, hv, hrefine⟩ := compileToElf_sound f out h
    obtain ⟨steps, hle, hrun⟩ := hrefine out.image out.prog hp hv fuel [0x400000000] mem0 zeroEnv
      res heval hno hnt hav
    have hargs : ∀ (s : VmState), s.getReg 1 = 0x400000000 → ∀ i (hi : i < [(0x400000000 : UInt64)].length),
        s.getReg (UInt8.ofNat (1 + i)) = [(0x400000000 : UInt64)][i] := by
      intro s hs i hi
      obtain rfl : i = 0 := by simpa using hi
      exact hs
    let C : Int64 := 9223372036854775807
    have hC : C.toInt = 2 ^ 63 - 1 := rfl
    let st1 : VmState := { st0 with cu := C }
    have hrk : (computeRanks out.prog)[st0.pc]! < (computeRanks out.prog)[out.prog.entryPc]! + 1 := by
      rw [hpc]; omega
    obtain ⟨c1, s1, hrun1⟩ := runFuel_rank out.prog _ hok _ st1 hfr (hpc ▸ hentry) hrk
    obtain ⟨c0, s0, hrun0⟩ := runFuel_rank out.prog _ hok _ st0 hfr (hpc ▸ hentry) hrk
    obtain ⟨s', hrunS, hmatch⟩ := hrun (max steps ((computeRanks out.prog)[out.prog.entryPc]! + 1))
      st1 (Nat.le_max_left _ _) (by show (steps : Int) ≤ C.toInt; rw [hC]; omega) hpc hfr hsz hrdy hmem (hargs st1 hr1)
    rw [hrun1 _ (Nat.le_max_right _ _)] at hrunS
    obtain ⟨rfl, rfl⟩ : c1 = outcomeExitCode res ∧ s1 = s' := by
      cases hrunS; exact ⟨rfl, rfl⟩
    have hshift := runFuel_cu_shift out.prog
      ((computeRanks out.prog)[out.prog.entryPc]! + 1) st0 C hcu
      (by have := Int64.toInt_lt st0.cu; rw [hC]; omega)
    rw [hrun1 _ (Nat.le_refl _), hrun0 _ (Nat.le_refl _)] at hshift
    simp only [StepOutcome.setCu, StepOutcome.halt.injEq] at hshift
    obtain ⟨rfl, hst⟩ := hshift
    have hcuB := runFuel_cu out.prog ((computeRanks out.prog)[out.prog.entryPc]! + 1) st0
    rw [hrun0 _ (Nat.le_refl _)] at hcuB
    exact ⟨s0, hrun0 _ hfuel, OutcomeMatch.of_setCu hst hmatch,
      by simpa [StepOutcome.cu] using hcuB⟩
  · cases hB

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_start_stepBound

end Trjitt.Lcnf
