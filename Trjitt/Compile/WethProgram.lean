import Trjitt.Compile.WethSpec
import Trjitt.Compile.WethLcnf
import Trjitt.Lcnf.Elf

/-!
# The deployed bytes of `wethTransfer` do what the Lean definition says

`wethElf_runs` joins the three links for this program:

1. `wethTransferLcnf_eq_lean_def` (written by `#trjitt_reflect_def` and checked by the
   kernel): the LCNF program evaluates to `wethTransfer` on every argument and memory;
2. `compileToElf_start_stepBound`: the program trjitt's loader and verifier produce from the
   bytes `compileToElf` wrote runs as the LCNF program evaluates, within `stepBound` steps;
3. `wethTransfer_spec`: what `wethTransfer` does to the serialized input.

The statement is about any `out` with `compileToElf wethTransferLcnf = .ok out` and any `B`
with `stepBound out.prog = some B`. Those two equations are what the emitter
`trjitt-compile` computes (it writes `out.elf` and prints `B`); they are hypotheses here, not
evaluated by the kernel.

## Reading it on chain

`st0` is the state in which the runtime starts the program: the entry pc, no call frames,
`r1` the address of the serialized input, and a memory whose input region holds the
serialized accounts and instruction data (`InputAt`, at least 31216 bytes, which is the
length of the input for this program's three accounts). `hcu` says the instruction's
remaining compute budget is at least `B`; each instruction costs one unit and the program
makes no syscall, so at most `B` units are consumed. The run exits normally. With an accepted
input `r0 = 0` and the input region is `credited` of the input: the runtime then copies the
two balances back into the accounts. Otherwise `r0` is a nonzero code, which the runtime
reports as the instruction's error, and memory is unchanged.

`wethElf_runs_scenario` is the same statement at `MainnetBench.scenarioVm`, the state that
`SolanaLift.Refine.start_rel` relates to the runtime model's initial state.
-/

namespace Trjitt.Compile.Weth
open Trjitt.Sbpf Trjitt.Lcnf

set_option autoImplicit false

/-- The source fuel at which the LCNF program is evaluated (`#trjitt_reflect_def` reports the
    least fuel that suffices; any larger one gives the same outcome). -/
def wethFuel : Nat := 256

/-- Register allocation succeeds on the first plan and emits at least one instruction.
    ELF construction and the step bound remain separate hypotheses of `wethElf_runs`. -/
theorem wethTransfer_alloc :
    ∃ (pl : AllocPlan) (code : List Insn),
      compileWith pl wethTransferLcnf = .ok code ∧
      compileAlloc wethTransferLcnf = .ok (pl, code) ∧
      pl.frame = 0 ∧ pl.spills = ∅ ∧ code ≠ [] := by
  let pl : AllocPlan :=
    { frame := 0, affine := affinity [] (eraseZeroQtyFun wethTransferLcnf).body ∅ }
  have h : (match compileWith pl wethTransferLcnf with
    | .ok (_ :: _) => true
    | _ => false) = true := by decide +kernel
  cases hc : compileWith pl wethTransferLcnf with
  | error _ => rw [hc] at h; cases h
  | ok code =>
    refine ⟨pl, code, hc, ?_, rfl, rfl, ?_⟩
    · unfold compileAlloc
      dsimp only
      rw [show compileWith { frame := 0, affine := affinity [] (eraseZeroQtyFun wethTransferLcnf).body ∅ }
        wethTransferLcnf = .ok code from hc]
    · intro he
      rw [hc, he] at h
      cases h

#trjitt_verify_axioms wethTransfer_alloc

/-- The successful allocation in `wethTransfer_alloc` reserves no frame words. -/
theorem wethTransfer_frameWords : frameWords wethTransferLcnf = 0 := by
  obtain ⟨pl, code, _, h, hz, _⟩ := wethTransfer_alloc
  simp only [frameWords, h, hz]

theorem wethElf_runs (out : CompiledElf) (h : compileToElf wethTransferLcnf = .ok out)
    (B : Nat) (hB : stepBound out.prog = some B)
    (st0 : VmState) (hpc : st0.pc = out.prog.entryPc) (hfr : st0.frames = #[])
    (hsz : 11 ≤ st0.regs.size) (hr1 : st0.getReg 1 = 0x400000000)
    (hin : InputAt st0.mem 0x400000000) (hd : 31216 ≤ st0.mem.input.data.size)
    (hcu : (B : Int) ≤ st0.cu.toInt) (sbpfFuel : Nat) (hfuel : B ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel st0 = .halt .ok st' ∧
      st0.cu.toInt - B ≤ st'.cu.toInt ∧
      ((Accepts st0.mem.input.data ∧ st'.getReg 0 = 0 ∧
          st'.mem = setInput st0.mem (credited st0.mem.input.data)) ∨
        (¬ Accepts st0.mem.input.data ∧ st'.getReg 0 ≠ 0 ∧ st'.mem = st0.mem)) := by
  have hev : evalLcnfFunWithGhost wethFuel wethTransferLcnf [0x400000000] st0.mem
      (fun _ => some .erased) = wethTransfer 0x400000000 st0.mem :=
    wethTransferLcnf_eq_lean_def 0x400000000 st0.mem wethFuel (by decide)
  have hcap : (wethFuel + 1) * out.prog.numSlots < 2 ^ 63 := by
    have := compileToElf_numSlots h
    unfold wethFuel; omega
  have hw := wethTransfer_frameWords
  obtain ⟨hacc, hrej⟩ := wethTransfer_spec hin hd
  by_cases a : Accepts st0.mem.input.data
  · obtain ⟨st', hrun, hm, hleft⟩ := compileToElf_start_stepBound wethTransferLcnf out h B hB
      wethFuel hcap st0.mem _ _ (hev.trans (hacc a)) (by nofun) (by nofun) (by nofun) st0 hpc hfr hsz hr1
      (by rw [hw]; exact frameReady_zero st0) (by rw [hw]; rfl)
      hcu sbpfFuel hfuel
    rw [hw] at hm
    exact ⟨st', hrun, hleft, .inl ⟨a, hm.2.1, hm.2.2⟩⟩
  · obtain ⟨code, hcode, e⟩ := hrej a
    obtain ⟨st', hrun, hm, hleft⟩ := compileToElf_start_stepBound wethTransferLcnf out h B hB
      wethFuel hcap st0.mem _ _ (hev.trans e) (by nofun) (by nofun) (by nofun) st0 hpc hfr hsz hr1
      (by rw [hw]; exact frameReady_zero st0) (by rw [hw]; rfl)
      hcu sbpfFuel hfuel
    rw [hw] at hm
    exact ⟨st', hrun, hleft, .inr ⟨a, by rw [hm.2.1]; exact hcode, hm.2.2⟩⟩

#trjitt_verify_axioms wethElf_runs

/-- The scenario state has the input bytes at `0x400000000` above its stack. -/
theorem inputAt_scenario (image : LoadedElf) (prog : VerifiedProgram) (input : ByteArray)
    (cu : Int64) (r2 : UInt64) :
    InputAt (MainnetBench.scenarioVm image prog input cu r2).mem 0x400000000 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  show (0x200000000 : UInt64).toNat + (Sbpf.zeroByteArray _).size ≤ (0x400000000 : UInt64).toNat
  rw [Sbpf.zeroByteArray, ElfReloc.zeroByteArray_size]
  have h2 : (0x200000000 : UInt64).toNat = 0x200000000 := by decide
  have h4 : (0x400000000 : UInt64).toNat = 0x400000000 := by decide
  rw [h2, h4]
  split
  · omega
  · split <;> omega

/-- `wethElf_runs` at the scenario state on a serialized input of at least 31216 bytes. -/
theorem wethElf_runs_scenario (out : CompiledElf) (h : compileToElf wethTransferLcnf = .ok out)
    (B : Nat) (hB : stepBound out.prog = some B) (input : ByteArray) (hd : 31216 ≤ input.size)
    (cu : Int64) (r2 : UInt64) (hcu : (B : Int) ≤ cu.toInt) (sbpfFuel : Nat)
    (hfuel : B ≤ sbpfFuel) :
    ∃ st' : VmState,
      runFuel out.prog defaultSyscallHandler sbpfFuel
          (MainnetBench.scenarioVm out.image out.prog input cu r2) = .halt .ok st' ∧
      cu.toInt - B ≤ st'.cu.toInt ∧
      ((Accepts input ∧ st'.getReg 0 = 0 ∧
          st'.mem = setInput (MainnetBench.scenarioVm out.image out.prog input cu r2).mem
            (credited input)) ∨
        (¬ Accepts input ∧ st'.getReg 0 ≠ 0 ∧
          st'.mem = (MainnetBench.scenarioVm out.image out.prog input cu r2).mem)) :=
  wethElf_runs out h B hB _ rfl rfl (by simp [MainnetBench.scenarioVm]) rfl
    (inputAt_scenario ..) hd hcu sbpfFuel hfuel

#trjitt_verify_axioms wethElf_runs_scenario

end Trjitt.Compile.Weth
