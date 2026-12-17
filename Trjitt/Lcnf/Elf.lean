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

What these theorems say about a run is limited by `LcnfRefines` itself: its step count is
existential with no upper bound, and `steps = 2 ^ 63` satisfies it for any program (the
`example` after its definition). The transport here is unaffected; once
`compileLcnfToSbpf_sound_outcome` exports a bound on `steps`, `LcnfRefines` takes it and
every theorem below carries it to the bytes.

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
    memory `mem'`; `.trap c` exits with `c`. This is the conclusion of
    `compileLcnfToSbpf_sound_outcome`.

    As stated, `steps` is only claimed to exist, and `steps = 2 ^ 63` satisfies the statement
    for every program: no `Int64` has `toInt ≥ 2 ^ 63`, so the hypothesis on compute units
    never holds. The statement says something about a run only together with an upper bound
    on `steps` below `2 ^ 63`; `compileCode_sound` builds `steps` from instruction counts but
    does not export a bound. -/
def LcnfRefines (f : LcnfFun) (prog : VerifiedProgram) : Prop :=
  ∀ (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal)
    (res : LcnfOutcome),
    evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res →
    res ≠ .outOfFuel → res ≠ .typeError →
    ∃ steps : Nat, ∀ (sbpfFuel : Nat) (st0 : VmState),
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

/-- `LcnfRefines` holds of every function and program, with `steps = 2 ^ 63` (see its
    docstring). -/
example (f : LcnfFun) (prog : VerifiedProgram) : LcnfRefines f prog :=
  fun _ _ _ _ _ _ _ _ => ⟨2 ^ 63, fun _ st0 _ hcu => absurd hcu (by have := Int64.toInt_lt st0.cu; omega)⟩

theorem compileLcnfToSbpf_refines {f : LcnfFun} {prog : VerifiedProgram}
    (h : compileLcnfToSbpf f = .ok prog) : LcnfRefines f prog :=
  fun fuel argVals mem0 zeroEnv res heval hno hnt =>
    compileLcnfToSbpf_sound_outcome f prog h fuel argVals mem0 zeroEnv res heval hno hnt

/-- Refinement passes to a program with the same code and the same entry. -/
theorem LcnfRefines.of_sameCode {f : LcnfFun} {p q : VerifiedProgram} (hp : LcnfRefines f p)
    (hsame : SameCode q p) (hentry : q.entryPc = p.entryPc) : LcnfRefines f q := by
  intro fuel argVals mem0 zeroEnv res heval hno hnt
  obtain ⟨steps, hrun⟩ := hp fuel argVals mem0 zeroEnv res heval hno hnt
  refine ⟨steps, fun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs => ?_⟩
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

/-! ### The state the runtime starts a program in -/

/-- **A one-argument function from the runtime's start state.** The runtime calls a program
    with `r1 = 0x400000000` (the address of the serialized input), no call frames and the
    input in guest memory. If `compileToElf f = .ok out` and `f` applied to `0x400000000` and
    `mem0` evaluates to `res` (not `.outOfFuel` or `.typeError`), there is `steps` such that
    from every state at `out.prog.entryPc` with no frames, 11 registers, `r1 = 0x400000000`,
    memory `mem0` and at least `steps` compute units, the run halts within `steps`
    instructions: `.ok v mem'` and `.abort code mem'` exit `.ok` with `r0` equal to `v` or
    `code` and memory `mem'` (on Solana a nonzero `r0` is the program's error code), and
    `.trap c` exits with `c`. The hypotheses on `st0` are the facts about the start state
    `MainnetBench.scenarioVm` provides (`compileToElf_scenario`). -/
theorem compileToElf_start (f : LcnfFun) (out : CompiledElf) (h : compileToElf f = .ok out)
    (fuel : Nat) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f [0x400000000] mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) :
    ∃ steps : Nat, ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel → (steps : Int) ≤ st0.cu.toInt →
      st0.pc = out.prog.entryPc → st0.frames = #[] → 11 ≤ st0.regs.size →
      st0.getReg 1 = 0x400000000 → st0.mem = mem0 →
      ∃ st' : VmState,
        runFuel out.prog defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
        OutcomeMatch res (outcomeExitCode res) st' := by
  obtain ⟨hp, hv, hrefine⟩ := compileToElf_sound f out h
  obtain ⟨steps, hrun⟩ := hrefine out.image out.prog hp hv fuel [0x400000000] mem0 zeroEnv res
    heval hno hnt
  refine ⟨steps, fun sbpfFuel st0 hf hcu hpc hfr hsz hr1 hmem => ?_⟩
  refine hrun sbpfFuel st0 hf hcu hpc hfr hsz hmem fun i hi => ?_
  obtain rfl : i = 0 := by simpa using hi
  exact hr1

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
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) :
    ∃ steps : Nat, ∀ sbpfFuel : Nat, steps ≤ sbpfFuel → (steps : Int) ≤ cu.toInt →
      ∃ st' : VmState,
        runFuel out.prog defaultSyscallHandler sbpfFuel
            (MainnetBench.scenarioVm out.image out.prog input cu r2) =
          .halt (outcomeExitCode res) st' ∧
        OutcomeMatch res (outcomeExitCode res) st' := by
  obtain ⟨steps, hrun⟩ := compileToElf_start f out h fuel _ zeroEnv res heval hno hnt
  exact ⟨steps, fun sbpfFuel hf hcu =>
    hrun sbpfFuel _ hf hcu rfl rfl (by simp [MainnetBench.scenarioVm]) rfl rfl⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileToElf_scenario

end Trjitt.Lcnf
