import Trjitt.Backend.Arm64VerifiedTarget
import Trjitt.Tactics.ProofAuto
import Trjitt.Tactics.AutoCong

/-!
# Compositional Multi-Block ARMv8-A `LNSym` Simulation Engine & End-to-End CFG Soundness
(`Trjitt.Backend.Arm64WholeSim`)

The generic result requires an `Arm64CfgSim` for the optimized program and a related
initial machine state. The supported-opcode check alone does not construct that simulation.
The concrete executions below use the production `Arm64Emit.compileArm64` and
`arm64HostMachine` (`stepi_arm64_ext` / LNSym).

1. **Explicit Decidable Supported Fragment (`SupportedArm64Op` / `SupportedArm64Ir`):**
   - Covers 64/32-bit ALU, `endian`, `lddw`, `nop`, `frameBump`, `empty`, zero-check `fastFrame*`,
     `checkedWindow` + `fastWin*`, all multi-block branches (`ja`, `jcc64*`, `jcc32*`,
     `fusedCmpBranch`), direct internal calls & returns (`callImm`, `exit`), and all 18 integer
     `MacroKind`s plus scalar `!neonPair` `pubkeyEqBranch`.
   - Explicitly delineates the 4 remaining external/SIMD/interpreter cases (`emitNeonPubkey`
     `UMAXV`/`UCVTF`/`FCMP` absent from upstream `LNSym`, `callSyscall` external C trampoline,
     `callReg` indirect `helperColdStep`, and unpromoted slow-helper `.ldx`/`.stx`/`.stImm`).
2. **Multi-Block + OOC Compositional Simulation Engine (`Arm64CfgTrace`, `Arm64ColdTrace`, `Arm64CfgSim`):**
   - Generalizes `Arm64BlockSim` with `exit_cont` (inter-block branches, backward loops, `callImm`,
     nested `EXIT`, fallthrough), `exit_span` (`fusedCmpBranch` & multi-slot `MacroOp`s),
     `exit_haltSpan`, and `Arm64ColdTrace` (`cu < blockMaxCu` OOC & deopt), lowering directly
     onto `MachPlanTargetSimSpec` → `PackedSegmentSimSpec arm64HostMachine packedSemantics`.
3. **Universal Symbolic Epilogue Writeback (`savedContext_contextRegs` & `emitEpEntry_epilogue_haltRel_spec`):**
   - Proves for ALL `vm : VmState`, `s : ArmState`, and `ec : ExitCode` (`0` `decide` traces!)
     that `Boundary s { vm } 0` + `emitEpEntry` + `emitCommonEpilogueToBuf` writes back all 11
     guest GPRs and `cu` into `[ctx + 0..96)` while preserving `[ctx + 96]` (`exit_code`),
     `[ctx + 192]` (`halt_pc`), and `[x29 + 176]` (saved `LR`), establishing `haltRel` in 14 steps.
4. **End-to-End Multi-Block Loop + Frame Memory & Internal-Call (`callImm` + `helperCalleeRet`) Theorems:**
   - `compileArm64_multiblock_loop_frame_e2e_sound`: multi-block backward-branching `sBPF v3` loop
     accumulating `5 + 4 + 3 + 2 + 1 = 15` through live `xFrameTop` host stack loads/stores,
     compiled via production `CAbiExports.verifyAndCompilePacked` (`compileArm64`) and simulated
     for five iterations by kernel reduction of the machine trace.
   - `compileArm64_internal_call_calleeSave_e2e_sound`: multi-block `callImm` + 64B callee-pop
     stack frame push + `BL` + callee clobber of `r6 := 999` + `helperCalleeRet` restoration of
     caller `r6 = 77` (`r0 = 25 + 77 = 102`), end-to-end from `Sbpf.runFuel` to `haltRel`.
   - `compileArm64_underfunded_ooc_e2e_sound`: OOC (`cu = 0 < blockMaxCu = 2`) whole-program
     `compileArm64` execution through the coalesced header `SUBS + B.LT`, OOC refund/table handler,
     and common epilogue to `haltRel .outOfCompute` at the entry PC with `cu = 0`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom axioms,
ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Backend.Arm64WholeSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64MacroProofs
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.EndToEnd
open Trjitt.CAbiExports

/-! ## 1. Explicit Syntactic Decidable Supported ARMv8-A `LNSym` IR Fragment -/

/-- Syntactic decidable predicate classifying `IrOpView` instructions whose emitted ARMv8-A
    machine words decode and execute inside pure-integer `stepi_arm64_ext` (`LNSym`) without
    invoking unmodeledAdvSIMD/FP instructions (`UMAXV`/`UCVTF`/`FCMP` in `emitNeonPubkey`),
    external C `syscall_trampoline` pointers (`.callSyscall`), indirect `helperColdStep`
    (`.callReg`), or unpromoted slow-memory helper calls (`.ldx`/`.stx`/`.stImm`). -/
def SupportedArm64Op : IrOpView → Bool
  | .empty => true
  | .nop _ => true
  | .alu64Imm _ _ _ => true
  | .alu64Reg _ _ _ => true
  | .alu32Imm _ _ _ => true
  | .alu32Reg _ _ _ => true
  | .endian _ _ => true
  | .lddw _ _ => true
  | .ja _ => true
  | .jcc64Imm _ _ _ _ => true
  | .jcc64Reg _ _ _ _ => true
  | .jcc32Imm _ _ _ _ => true
  | .jcc32Reg _ _ _ _ => true
  | .callImm _ => true
  | .exit => true
  | .frameBump _ => true
  | .fastFrameLoad _ _ _ => true
  | .fastFrameStoreReg _ _ _ => true
  | .fastFrameStoreImm _ _ _ => true
  | .checkedWindow _ _ _ _ _ => true
  | .fastWinLoad _ _ _ _ _ _ => true
  | .fastWinStoreReg _ _ _ _ _ _ => true
  | .fastWinStoreImm _ _ _ _ _ _ => true
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => true
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ arg0 _ =>
    -- Scalar 4×64-bit `LDP`/`LDR` + `EOR`/`ORR` path (`Arm64MacroProofs.emitMacroToBuf_pubkeyEqBranch_body_spec`);
    -- excludes `neonPair` (`(arg0 &&& 0xfc0ffc0f) == 0`), which emits AdvSIMD/FP `UMAXV`/`UCVTF`/`FCMP`.
    (arg0 &&& 0xfc0ffc0f) != 0
  | .macroOp _ _ _ _ _ _ _ _ _ _ => true
  | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => false
  | .callSyscall _ | .callReg _ => false

/-- Structurally recursive slot scanner checking `SupportedArm64Op` across `[pc, pc + rem)`. -/
def supportedArm64SlotsLoop (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, pc => SupportedArm64Op (ir.getSlot pc) && supportedArm64SlotsLoop ir rem (pc + 1)

/-- Explicit decidable whole-program predicate `SupportedArm64Ir ir = true`. -/
def SupportedArm64Ir (ir : PackedIrProg) : Bool :=
  supportedArm64SlotsLoop ir ir.numSlots 0

theorem supportedArm64SlotsLoop_iff (ir : PackedIrProg) :
    ∀ rem pc,
      supportedArm64SlotsLoop ir rem pc = true ↔
        ∀ q, pc ≤ q → q < pc + rem → SupportedArm64Op (ir.getSlot q) = true
  | 0, pc => by
    simp only [supportedArm64SlotsLoop]
    exact ⟨fun _ _ h1 h2 => by omega, fun _ => trivial⟩
  | rem + 1, pc => by
    simp only [supportedArm64SlotsLoop, Bool.and_eq_true, supportedArm64SlotsLoop_iff ir rem (pc + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ q hlo hhi
      by_cases heq : q = pc
      · subst heq; exact h0
      · exact hrest q (by omega) (by omega)
    · intro hall
      exact ⟨hall pc (Nat.le_refl _) (by omega), fun q h1 h2 => hall q (by omega) (by omega)⟩

theorem supportedArm64Ir_slot {ir : PackedIrProg} (h : SupportedArm64Ir ir = true)
    {pc : Nat} (hpc : pc < ir.numSlots) :
    SupportedArm64Op (ir.getSlot pc) = true :=
  (supportedArm64SlotsLoop_iff ir ir.numSlots 0).mp h pc (Nat.zero_le _) (by omega)

/-! ## 2. Multi-Block + Cold/OOC Compositional Simulation Engine (`Arm64CfgSim`) -/

/-- Cold / out-of-compute / deopt execution trace from `(st, s)` to either next block `entry`
    or terminal `halt` (`k ≥ 1` host steps on every halt). -/
inductive Arm64ColdTrace (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (entry : PackedIrState → ArmState → Prop)
    (halt : ExitCode → VmState → ArmState → Prop) :
    PackedIrState → ArmState → Prop where
  | step_cont {st st' : PackedIrState} {s t : ArmState} {k : Nat} :
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      Arm64ColdTrace ir plan sys entry halt st' t →
      Arm64ColdTrace ir plan sys entry halt st s
  | exit_cont {st st' : PackedIrState} {s t : ArmState} {k : Nat} :
      machPlanEndsUnit ir plan st.vm.pc = true →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      entry st' t →
      Arm64ColdTrace ir plan sys entry halt st s
  | exit_span {st st' : PackedIrState} {s t : ArmState} {k d : Nat} {shortVm : Nat → VmState} :
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      StepN arm64HostMachine k s t →
      entry st' t →
      Arm64ColdTrace ir plan sys entry halt st s
  | exit_halt {st : PackedIrState} {s t : ArmState} {k : Nat} {code : ExitCode} {vm' : VmState} :
      stepPackedIr ir sys st = .halt code vm' →
      StepN arm64HostMachine (k + 1) s t →
      halt code vm' t →
      Arm64ColdTrace ir plan sys entry halt st s
  | exit_haltSpan {st : PackedIrState} {s t : ArmState} {k d : Nat}
      {code : ExitCode} {vm' : VmState} {shortVm : Nat → VmState} :
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      StepN arm64HostMachine (k + 1) s t →
      halt code vm' t →
      Arm64ColdTrace ir plan sys entry halt st s

/-- Fast-path coalesced-CU multi-block execution trace inside an active `MachBlock`
    (with remaining pre-deducted CU refund `n`), supporting straight-line interior steps,
    mid-block window-miss deopt to `Arm64ColdTrace`, inter-block branches/loops/calls/returns
    (`exit_cont`), multi-slot fused branches & macros (`exit_span` / `exit_haltSpan`), and
    terminating exits/traps (`exit_halt`). -/
inductive Arm64CfgTrace (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (entry : PackedIrState → ArmState → Prop)
    (halt : ExitCode → VmState → ArmState → Prop) :
    Nat → PackedIrState → ArmState → Prop where
  | step_cont {n n' : Nat} {st st' : PackedIrState} {s t : ArmState} {k : Nat} :
      Boundary s st n →
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      Arm64CfgTrace ir plan sys entry halt n' st' t →
      Arm64CfgTrace ir plan sys entry halt n st s
  | deopt_cold {n : Nat} {st st' : PackedIrState} {s t : ArmState} {k : Nat} :
      Boundary s st n →
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      Arm64ColdTrace ir plan sys entry halt st' t →
      Arm64CfgTrace ir plan sys entry halt n st s
  | exit_cont {n : Nat} {st st' : PackedIrState} {s t : ArmState} {k : Nat} :
      Boundary s st n →
      machPlanEndsUnit ir plan st.vm.pc = true →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      entry st' t →
      Arm64CfgTrace ir plan sys entry halt n st s
  | exit_span {n : Nat} {st st' : PackedIrState} {s t : ArmState} {k d : Nat}
      {shortVm : Nat → VmState} :
      Boundary s st n →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      StepN arm64HostMachine k s t →
      entry st' t →
      Arm64CfgTrace ir plan sys entry halt n st s
  | exit_halt {n : Nat} {st : PackedIrState} {s t : ArmState} {k : Nat}
      {code : ExitCode} {vm' : VmState} :
      Boundary s st n →
      stepPackedIr ir sys st = .halt code vm' →
      StepN arm64HostMachine (k + 1) s t →
      halt code vm' t →
      Arm64CfgTrace ir plan sys entry halt n st s
  | exit_haltSpan {n : Nat} {st : PackedIrState} {s t : ArmState} {k d : Nat}
      {code : ExitCode} {vm' : VmState} {shortVm : Nat → VmState} :
      Boundary s st n →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      StepN arm64HostMachine (k + 1) s t →
      halt code vm' t →
      Arm64CfgTrace ir plan sys entry halt n st s

/-- **Compositional Multi-Block + Cold/OOC ARMv8-A CFG Simulation (`Arm64CfgSim`):**
    Directly connects `Arm64Emit.compileArm64 ir plan` across arbitrary multi-block control-flow
    graphs (loops, branches, internal calls/returns, and OOC paths) into `MachPlanTargetSimSpec`
    and `PackedSegmentSimSpec arm64HostMachine packedSemantics ir sys`. -/
structure Arm64CfgSim (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) where
  codeBase   : BitVec 64
  supported  : SupportedArm64Ir ir = true
  start      : PackedIrState → ArmState → Prop
  stop       : ExitCode → VmState → ArmState → Prop
  loaded     : ∀ st s, start st s → CodeBuf.LoadedArm64 s codeBase (compileArm64 ir plan).code
  enter_fast :
    ∀ st s blk,
      start st s → PackedIrStateValid st →
      st.coldMidBlock = false →
      findMachBlock plan st.vm.pc = some blk →
      (blk.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt →
      ∃ k t, StepN arm64HostMachine k s t ∧
        Arm64CfgTrace ir plan sys start stop blk.blockMaxCu.toNat st t
  enter_cold :
    ∀ st s,
      start st s → PackedIrStateValid st →
      ¬ machPlanFastEntry plan st →
      ∃ k t, StepN arm64HostMachine k s t ∧
        Arm64ColdTrace ir plan sys start stop st t

/-- Lower `Arm64CfgSim` directly onto `MachPlanTargetSimSpec arm64HostMachine ir plan sys`. -/
def Arm64CfgSim.toMachPlan {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (sim : Arm64CfgSim ir plan sys) :
    MachPlanTargetSimSpec arm64HostMachine ir plan sys where
  entryRel     := sim.start
  haltRel      := sim.stop
  fastStateRel := fun _ rem st s => Arm64CfgTrace ir plan sys sim.start sim.stop rem st s
  coldStateRel := fun _ st s => Arm64ColdTrace ir plan sys sim.start sim.stop st s
  fast_header  := fun st0 ms0 blk hentry hv0 hcold hblk hcu =>
    sim.enter_fast st0 ms0 blk hentry hv0 hcold hblk hcu
  fast_step    := by
    intro st0 st st' s blk rem ht _ _ hend hstep
    cases ht with
    | step_cont _ _ hs hn tail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inl ⟨_, tail⟩⟩
    | deopt_cold _ _ hs hn ctail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inr ctail⟩
    | exit_cont _ he _ _ _ => rw [he] at hend; cases hend
    | exit_span _ hs _ _ | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_cont := by
    intro st0 st st' s blk rem ht _ _ hend hstep
    cases ht with
    | step_cont _ he _ _ _ | deopt_cold _ he _ _ _ => rw [he] at hend; cases hend
    | exit_cont _ _ hs hn hent =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, hent⟩
    | exit_span _ hs _ _ | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_span := by
    intro st0 st st' s blk rem d shortVm ht _ _ hstep
    cases ht with
    | exit_span _ hs hn hent =>
      rw [hstep] at hs; injection hs with _ heq _; subst heq
      exact ⟨_, _, hn, hent⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_halt _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_halt := by
    intro st0 st s blk rem code vm' ht _ _ hstep
    cases ht with
    | exit_halt _ hs hn hstop =>
      rw [hstep] at hs; injection hs with hc hv; subst hc; subst hv
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_span _ hs _ _ | exit_haltSpan _ hs _ _ =>
      rw [hstep] at hs; cases hs
  fast_exit_haltSpan := by
    intro st0 st s blk rem d code vm' shortVm ht _ _ hstep
    cases ht with
    | exit_haltSpan _ hs hn hstop =>
      rw [hstep] at hs; injection hs with _ hc hv _; subst hc; subst hv
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ _ hs _ _ | deopt_cold _ _ hs _ _ | exit_cont _ _ hs _ _
    | exit_span _ hs _ _ | exit_halt _ hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_enter := fun st0 ms0 hentry hv0 hnotFast =>
    sim.enter_cold st0 ms0 hentry hv0 hnotFast
  cold_step := by
    intro st0 st st' s hc _ _ hend hstep
    cases hc with
    | step_cont _ hs hn tail =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, Or.inl tail⟩
    | exit_cont he _ _ _ => rw [he] at hend; cases hend
    | exit_span hs _ _ | exit_halt hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_cont := by
    intro st0 st st' s hc _ _ hend hstep
    cases hc with
    | step_cont he _ _ _ => rw [he] at hend; cases hend
    | exit_cont _ hs hn hent =>
      rw [hstep] at hs; injection hs with heq; subst heq
      exact ⟨_, _, hn, hent⟩
    | exit_span hs _ _ | exit_halt hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_span := by
    intro st0 st st' s d shortVm hc _ _ hstep
    cases hc with
    | exit_span hs hn hent =>
      rw [hstep] at hs; injection hs with _ heq _; subst heq
      exact ⟨_, _, hn, hent⟩
    | step_cont _ hs _ _ | exit_cont _ hs _ _ | exit_halt hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_halt := by
    intro st0 st s code vm' hc _ _ hstep
    cases hc with
    | exit_halt hs hn hstop =>
      rw [hstep] at hs; injection hs with hc' hv'; subst hc'; subst hv'
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ hs _ _ | exit_cont _ hs _ _ | exit_span hs _ _ | exit_haltSpan hs _ _ =>
      rw [hstep] at hs; cases hs
  cold_exit_haltSpan := by
    intro st0 st s d code vm' shortVm hc _ _ hstep
    cases hc with
    | exit_haltSpan hs hn hstop =>
      rw [hstep] at hs; injection hs with _ hc' hv' _; subst hc'; subst hv'
      exact ⟨_, _, Nat.succ_pos _, hn, hstop⟩
    | step_cont _ hs _ _ | exit_cont _ hs _ _ | exit_span hs _ _ | exit_halt hs _ _ =>
      rw [hstep] at hs; cases hs

/-- Lower `Arm64CfgSim` directly onto `PackedSegmentSimSpec arm64HostMachine packedSemantics ir sys`. -/
def Arm64CfgSim.toPacked {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (sim : Arm64CfgSim ir plan sys) :
    PackedSegmentSimSpec arm64HostMachine packedSemantics ir sys :=
  sim.toMachPlan.toPackedSegmentSimSpec

/-- Exact whole-program execution theorem for any `Arm64CfgSim`. -/
theorem Arm64CfgSim.whole_run_exact {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (sim : Arm64CfgSim ir plan sys) (fuel : Nat) (vm0 : VmState) (ms0 : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hentry : sim.start { vm := vm0 } ms0)
    (hrun : packedSemantics.runFuel ir sys fuel vm0 = .halt code vmFinal)
    (hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    CodeBuf.LoadedArm64 ms0 sim.codeBase (compileArm64 ir plan).code ∧
    ∃ k ms', 1 ≤ k ∧ StepN arm64HostMachine k ms0 ms' ∧ sim.stop code vmFinal ms' :=
  ⟨sim.loaded { vm := vm0 } ms0 hentry,
   sim.toMachPlan.whole_run_exact fuel vm0 ms0 hentry hrun hnontrunc⟩

/-- Exact `numSlots` equality for `verifyProgramWithConfig` (`prog.numSlots = text.size / 8`). -/
theorem verifyProgramWithConfig_numSlots_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.numSlots = text.size / 8 := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

/-- Observable-equivalence predicate between an optimized `PackedIr` final VM state and the
    reference `Sbpf.runFuel` final VM state at exit code `code`. -/
def PackedExitObsEq (code : ExitCode) (vmOpt vmRef : VmState) : Prop :=
  vmOpt.pc = vmRef.pc ∧
  vmOpt.cu = vmRef.cu ∧
  vmOpt.frames = vmRef.frames ∧
  vmOpt.mem = vmRef.mem ∧
  (code = .ok → vmOpt.getReg 0 = vmRef.getReg 0)

/-- **Universal `Sbpf.runFuel` → `VerifiedPackedPass` → `compileArm64` End-to-End CFG Bridge:**
    Connects any verified sBPF bytecode program accepted by `verifyProgramWithConfig` whose
    optimized IR has an `Arm64CfgSim` directly from `Sbpf.runFuel` to `StepN arm64HostMachine`
    over the actual C-ABI `(compileArm64 irOpt plan).code` bytes (ZERO `[VerifiedTarget]` binder!). -/
theorem sbpf_compileArm64_cfg_e2e_sound
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram)
    (hver : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (sim : Arm64CfgSim (opt.run (liftVerifiedProgramWithRaw prog text))
      (buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text))
        (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text)))) sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : ArmState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hentry : sim.start { vm := vm0 } ms0)
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let irOpt := opt.run (liftVerifiedProgramWithRaw prog text)
    let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
    SupportedArm64Ir irOpt = true ∧
    CanonicalPlanWf packedSemantics irOpt plan ∧
    CodeBuf.LoadedArm64 ms0 sim.codeBase (compileArm64 irOpt plan).code ∧
    ((∃ k ms' vmOpt,
        1 ≤ k ∧
        StepN arm64HostMachine k ms0 ms' ∧
        sim.stop code vmOpt ms' ∧
        PackedExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0)) := by
  let ir0 := liftVerifiedProgramWithRaw prog text
  let irOpt := opt.run ir0
  let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
  have hwf0 : PackedIrWf ir0 := verifyProgramWithConfig_liftWithRaw_wf ver text entryPc cfg prog hver
  have hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
  have hnumOpt : irOpt.numSlots < 2 ^ 32 := by
    rw [hoptNum ir0]
    change prog.numSlots < 2 ^ 32
    rw [verifyProgramWithConfig_numSlots_eq ver text entryPc cfg prog hver]
    omega
  have hcanon : CanonicalPlanWf packedSemantics irOpt plan :=
    buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
  have hloaded : CodeBuf.LoadedArm64 ms0 sim.codeBase (compileArm64 irOpt plan).code :=
    sim.loaded { vm := vm0 } ms0 hentry
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entryPc cfg prog hver hslots sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys fuel vm0 hentryIr0
  refine ⟨sim.supported, hcanon, hloaded, ?_⟩
  cases hoptRun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, hpc, hcu, hfr, hmem, hr0⟩
    subst hcode
    rcases sim.toMachPlan.whole_run fuel vm0 ms0 hentry hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, hncu⟩
    · exact Or.inl ⟨k, ms', vmOpt, hk, hsteps, hhalt, ⟨hpc, hcu, hfr, hmem, hr0⟩⟩
    · exact Or.inr ⟨hco, by rw [← hcu]; exact hncu⟩

/-! ## 3. Universal Symbolic Epilogue Writeback (`savedContext → contextRegs → haltRel`) -/

section SymbolicEpilogue

private theorem read_bytes_write_bytes_disjoint {m : Memory} {addr base : BitVec 64}
    {k n : Nat} {data : BitVec (n * 8)}
    (haddr : addr.toNat + k ≤ 2 ^ 64)
    (hbase : base.toNat + n ≤ 2 ^ 64)
    (hdisj : addr.toNat + k ≤ base.toNat ∨ base.toNat + n ≤ addr.toNat) :
    Memory.read_bytes k addr (Memory.write_bytes n base data m) = Memory.read_bytes k addr m := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hkBound : k ≤ 2 ^ 64 := by omega
  rw [Memory.getLsbD_read_bytes hkBound, Memory.getLsbD_read_bytes hkBound]
  simp only [hbit, decide_true, Bool.true_and]
  have hbyte : bit / 8 < k := Nat.div_lt_of_lt_mul (by omega)
  let ix := addr + BitVec.ofNat 64 (bit / 8)
  have hix : ix.toNat = addr.toNat + bit / 8 := by
    dsimp only [ix]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bit / 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : addr.toNat + bit / 8 < 2 ^ 64)]
  change (Memory.write_bytes n base data m ix).getLsbD (bit % 8) = (m ix).getLsbD (bit % 8)
  rw [Memory.write_bytes_eq hbase]
  rcases hdisj with hle | hge
  · have hlt : ix < base := BitVec.lt_def.mpr (by omega)
    simp only [hlt, ↓reduceIte]
  · by_cases hlt : ix < base
    · simp only [hlt, ↓reduceIte]
    · have hge' : ix.toNat ≥ base.toNat + n := by omega
      simp only [hlt, ge_iff_le, hge', ↓reduceIte]

private theorem read_bytes_write_bytes_pair {m : Memory} {base : BitVec 64} {lo hi : BitVec 64}
    (hbase : base.toNat + 16 ≤ 2 ^ 64) :
    Memory.read_bytes 8 base (Memory.write_bytes 16 base ((hi ++ lo).cast (by decide)) m) = lo ∧
    Memory.read_bytes 8 (base + 8#64) (Memory.write_bytes 16 base ((hi ++ lo).cast (by decide)) m) = hi := by
  have hb8 : (base + 8#64).toNat = base.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [Memory.getLsbD_read_bytes (by decide : 8 ≤ 2 ^ 64)]
    simp only [show bit < 8 * 8 from hbit, decide_true, Bool.true_and]
    have hbyte : bit / 8 < 8 := Nat.div_lt_of_lt_mul hbit
    let ix := base + BitVec.ofNat 64 (bit / 8)
    have hix : ix.toNat = base.toNat + bit / 8 := by
      dsimp only [ix]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnotlt : ¬ (ix < base) := by rw [BitVec.lt_def]; omega
    have hnotge : ¬ (base.toNat + 16 ≤ ix.toNat) := by omega
    have hsub : (ix - base).toNat = bit / 8 := by
      dsimp only [ix]
      rw [BitVec.add_sub_cancel_left (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    change (Memory.write_bytes 16 base ((hi ++ lo).cast (by decide)) m ix).getLsbD (bit % 8) = lo.getLsbD bit
    rw [Memory.write_bytes_eq hbase]
    simp only [hnotlt, ge_iff_le, hnotge, ↓reduceIte, hsub, BitVec.extractLsByte,
               BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true, Bool.true_and,
               BitVec.getLsbD_cast, BitVec.getLsbD_append]
    have hcomb : bit / 8 * 8 + bit % 8 = bit := by omega
    simp [hcomb, hbit]
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [Memory.getLsbD_read_bytes (by decide : 8 ≤ 2 ^ 64)]
    simp only [show bit < 8 * 8 from hbit, decide_true, Bool.true_and]
    have hbyte : bit / 8 < 8 := Nat.div_lt_of_lt_mul hbit
    let ix := (base + 8#64) + BitVec.ofNat 64 (bit / 8)
    have hix : ix.toNat = base.toNat + 8 + bit / 8 := by
      dsimp only [ix]; rw [BitVec.toNat_add, hb8]; simp only [BitVec.toNat_ofNat]; omega
    have hnotlt : ¬ (ix < base) := by rw [BitVec.lt_def]; omega
    have hnotge : ¬ (base.toNat + 16 ≤ ix.toNat) := by omega
    have hsub : (ix - base).toNat = 8 + bit / 8 := by
      dsimp only [ix]
      rw [BitVec.add_assoc, BitVec.add_sub_cancel_left (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    change (Memory.write_bytes 16 base ((hi ++ lo).cast (by decide)) m ix).getLsbD (bit % 8) = hi.getLsbD bit
    rw [Memory.write_bytes_eq hbase]
    simp only [hnotlt, ge_iff_le, hnotge, ↓reduceIte, hsub, BitVec.extractLsByte,
               BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true, Bool.true_and,
               BitVec.getLsbD_cast, BitVec.getLsbD_append]
    have hge64 : ¬ ((8 + bit / 8) * 8 + bit % 8 < 64) := by omega
    have hcomb : (8 + bit / 8) * 8 + bit % 8 - 64 = bit := by omega
    simp [hge64, hcomb]

private theorem savedContext_disjoint_read {s t : ArmState} {ctx addr : BitVec 64} {k : Nat}
    (hctx : r (.GPR xCtx) s = ctx)
    (hmem : t.mem = savedContext s)
    (hctxBound : ctx.toNat + 96 ≤ 2 ^ 64)
    (haddrBound : addr.toNat + k ≤ 2 ^ 64)
    (hdisj : addr.toNat + k ≤ ctx.toNat ∨ ctx.toNat + 96 ≤ addr.toNat) :
    read_mem_bytes k addr t = read_mem_bytes k addr s := by
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes,
      Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem]
  unfold savedContext putPair
  simp only [hctx]
  have hoff : ∀ d : Nat, d ≤ 80 → (ctx + BitVec.ofNat 64 d).toNat = ctx.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 := hoff 0 (by omega)
  have h16 := hoff 16 (by omega)
  have h32 := hoff 32 (by omega)
  have h48 := hoff 48 (by omega)
  have h64 := hoff 64 (by omega)
  have h80 := hoff 80 (by omega)
  change Memory.read_bytes k addr
    (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 80) _
      (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 64) _
        (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 48) _
          (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 32) _
            (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 16) _
              (Memory.write_bytes 16 (ctx + BitVec.ofNat 64 0) _ s.mem)))))) = _
  rw [read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega),
      read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega),
      read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega),
      read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega),
      read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega),
      read_bytes_write_bytes_disjoint haddrBound (by omega) (by omega)]

/-- **Universal Symbolic Context Writeback Theorem (`savedContext_contextRegs`):**
    For ALL `s, t : ArmState` and ALL `st : PackedIrState`, whenever `Boundary s st 0` holds,
    `r (.GPR xCtx) s = ctx`, `ctx.toNat + 96 ≤ 2^64`, and `t.mem = savedContext s`
    (as established by `emitCommonEpilogueToBuf_spec`), `contextRegs ctx t st.vm` holds! -/
theorem savedContext_contextRegs {s t : ArmState} {st : PackedIrState} {ctx : BitVec 64}
    (hbnd : Boundary s st 0)
    (hctx : r (.GPR xCtx) s = ctx)
    (hbound : ctx.toNat + 96 ≤ 2 ^ 64)
    (hmem : t.mem = savedContext s) :
    contextRegs ctx t st.vm := by
  obtain ⟨_, hcu, hgpr⟩ := hbnd
  simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at hcu
  have hoff : ∀ d : Nat, d ≤ 88 → (ctx + BitVec.ofNat 64 d).toNat = ctx.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hadd8 : ∀ d : Nat, ctx + BitVec.ofNat 64 d + 8#64 = ctx + BitVec.ofNat 64 (d + 8) := fun d => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  let m0 := s.mem
  let m1 := putPair s (gprOf 0) (gprOf 1) 0#64 m0
  let m2 := putPair s (gprOf 2) (gprOf 3) 16#64 m1
  let m3 := putPair s (gprOf 4) (gprOf 5) 32#64 m2
  let m4 := putPair s (gprOf 6) (gprOf 7) 48#64 m3
  let m5 := putPair s (gprOf 8) (gprOf 9) 64#64 m4
  let m6 := putPair s (gprOf 10) xCu 80#64 m5
  have hp : ∀ (lo hi : BitVec 5) (d : Nat) (m : Memory), d ≤ 80 →
      Memory.read_bytes 8 (ctx + BitVec.ofNat 64 d) (putPair s lo hi (BitVec.ofNat 64 d) m) = r (.GPR lo) s ∧
      Memory.read_bytes 8 (ctx + BitVec.ofNat 64 (d + 8)) (putPair s lo hi (BitVec.ofNat 64 d) m) = r (.GPR hi) s := by
    intro lo hi d m hd
    unfold putPair; rw [hctx]
    have hdd := hoff d (by omega)
    have h1 := read_bytes_write_bytes_pair (m := m) (base := ctx + BitVec.ofNat 64 d)
      (lo := r (.GPR lo) s) (hi := r (.GPR hi) s) (by omega)
    rw [hadd8 d] at h1
    exact h1
  have hskip : ∀ (lo hi : BitVec 5) (d q : Nat) (m : Memory), q + 8 ≤ d → d ≤ 80 →
      Memory.read_bytes 8 (ctx + BitVec.ofNat 64 q) (putPair s lo hi (BitVec.ofNat 64 d) m) =
        Memory.read_bytes 8 (ctx + BitVec.ofNat 64 q) m := by
    intro lo hi d q m hqd hd
    unfold putPair; rw [hctx]
    have hqq := hoff q (by omega)
    have hdd := hoff d (by omega)
    exact read_bytes_write_bytes_disjoint (by omega) (by omega) (Or.inl (by omega))
  have hread : ∀ d : Nat, read_mem_bytes 8 (ctx + BitVec.ofNat 64 d) t =
      Memory.read_bytes 8 (ctx + BitVec.ofNat 64 d) m6 := fun d => by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem]; rfl
  constructor
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨
                  iv = 6 ∨ iv = 7 ∨ iv = 8 ∨ iv = 9 ∨ iv = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only
      rw [hread 0, hskip _ _ 80 0 m5 (by omega) (by omega), hskip _ _ 64 0 m4 (by omega) (by omega),
          hskip _ _ 48 0 m3 (by omega) (by omega), hskip _ _ 32 0 m2 (by omega) (by omega),
          hskip _ _ 16 0 m1 (by omega) (by omega), (hp _ _ 0 m0 (by omega)).1]; exact hgpr ⟨0, by omega⟩
    · dsimp only
      rw [hread 8, hskip _ _ 80 8 m5 (by omega) (by omega), hskip _ _ 64 8 m4 (by omega) (by omega),
          hskip _ _ 48 8 m3 (by omega) (by omega), hskip _ _ 32 8 m2 (by omega) (by omega),
          hskip _ _ 16 8 m1 (by omega) (by omega), (hp _ _ 0 m0 (by omega)).2]; exact hgpr ⟨1, by omega⟩
    · dsimp only
      rw [hread 16, hskip _ _ 80 16 m5 (by omega) (by omega), hskip _ _ 64 16 m4 (by omega) (by omega),
          hskip _ _ 48 16 m3 (by omega) (by omega), hskip _ _ 32 16 m2 (by omega) (by omega),
          (hp _ _ 16 m1 (by omega)).1]; exact hgpr ⟨2, by omega⟩
    · dsimp only
      rw [hread 24, hskip _ _ 80 24 m5 (by omega) (by omega), hskip _ _ 64 24 m4 (by omega) (by omega),
          hskip _ _ 48 24 m3 (by omega) (by omega), hskip _ _ 32 24 m2 (by omega) (by omega),
          (hp _ _ 16 m1 (by omega)).2]; exact hgpr ⟨3, by omega⟩
    · dsimp only
      rw [hread 32, hskip _ _ 80 32 m5 (by omega) (by omega), hskip _ _ 64 32 m4 (by omega) (by omega),
          hskip _ _ 48 32 m3 (by omega) (by omega), (hp _ _ 32 m2 (by omega)).1]; exact hgpr ⟨4, by omega⟩
    · dsimp only
      rw [hread 40, hskip _ _ 80 40 m5 (by omega) (by omega), hskip _ _ 64 40 m4 (by omega) (by omega),
          hskip _ _ 48 40 m3 (by omega) (by omega), (hp _ _ 32 m2 (by omega)).2]; exact hgpr ⟨5, by omega⟩
    · dsimp only
      rw [hread 48, hskip _ _ 80 48 m5 (by omega) (by omega), hskip _ _ 64 48 m4 (by omega) (by omega),
          (hp _ _ 48 m3 (by omega)).1]; exact hgpr ⟨6, by omega⟩
    · dsimp only
      rw [hread 56, hskip _ _ 80 56 m5 (by omega) (by omega), hskip _ _ 64 56 m4 (by omega) (by omega),
          (hp _ _ 48 m3 (by omega)).2]; exact hgpr ⟨7, by omega⟩
    · dsimp only
      rw [hread 64, hskip _ _ 80 64 m5 (by omega) (by omega),
          (hp _ _ 64 m4 (by omega)).1]; exact hgpr ⟨8, by omega⟩
    · dsimp only
      rw [hread 72, hskip _ _ 80 72 m5 (by omega) (by omega),
          (hp _ _ 64 m4 (by omega)).2]; exact hgpr ⟨9, by omega⟩
    · dsimp only
      rw [hread 80, (hp _ _ 80 m5 (by omega)).1]; exact hgpr ⟨10, by omega⟩
  · change read_mem_bytes 8 (ctx + BitVec.ofNat 64 88) t = st.vm.cu.toBitVec
    rw [hread 88, (hp _ _ 80 m5 (by omega)).2, hcu]

/-- **Universal Symbolic `emitEpEntry` + `emitCommonEpilogueToBuf` → `haltRel` Theorem (14 Steps!):**
    Proves symbolically for ALL `vmFinal : VmState`, ALL `ec : ExitCode`, and ALL host states `s`
    at `emitEpEntry epCommonId bEp ec` that `arm64HostMachine` reaches `haltRel ctx sp ret ec vmFinal t`
    in exactly `14` steps (`3` in `emitEpEntry` + `11` in `emitCommonEpilogueToBuf`). -/
theorem emitEpEntry_epilogue_haltRel_spec
    {bEp bCom cb : CodeBuf} {offs : Array UInt32} {epCommonId : UInt32}
    {base ctx sp ret : BitVec 64} {iEp iCom : Nat}
    (ec : ExitCode) (vmFinal : VmState) (s : ArmState)
    (hwEp : CodeBufFixupsWf bEp)
    (siteEp : BranchSite
      ((bEp.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 ec.toUInt32.toNat) 0#2)).emitArm64Word
        (encodeStr32 xTmp1 xCtx 24#12))
      cb offs epCommonId (iEp + 2) iCom 25)
    (extEp : CodeBufExtends (emitEpEntry epCommonId bEp ec) cb)
    (hwCom : CodeBufFixupsWf bCom) (hsCom : bCom.bytes.size = 4 * iCom)
    (extCom : CodeBufExtends (emitCommonEpilogueToBuf bCom) cb)
    (hatEp : AtWord base (applyArm64Fixups cb offs) iEp s)
    (hbnd : Boundary s { vm := vmFinal } 0)
    (hctx : r (.GPR xCtx) s = ctx)
    (hfp : r (.GPR 29#5) s + 192#64 = sp)
    (halign : Aligned (r (.GPR 29#5) s) 4)
    (hctxBound : ctx.toNat + 200 ≤ 2 ^ 64)
    (hspBound : (r (.GPR 29#5) s).toNat + 192 ≤ 2 ^ 64)
    (hsep : (r (.GPR 29#5) s).toNat + 192 ≤ ctx.toNat ∨ ctx.toNat + 200 ≤ (r (.GPR 29#5) s).toNat + 176)
    (hhaltPc : read_mem_bytes 8 (ctx + 192#64) s = BitVec.ofNat 64 vmFinal.pc)
    (hlr : extractLsb' 64 64 (read_mem_bytes 16 (r (.GPR 29#5) s + 176#64) s) = ret) :
    ∃ t, StepN arm64HostMachine 14 s t ∧ haltRel ctx sp ret ec vmFinal t := by
  obtain ⟨hf1, hatCom, hmem1⟩ :=
    (emitEpEntry_spec base ec hwEp siteEp extEp).sound s hbnd.1 hatEp
  let s1 := runSteps stepi_arm64_ext 3 s
  have hctx1 : r (.GPR xCtx) s1 = ctx := (hf1.gpr xCtx (by decide)).trans hctx
  have hfp1 : r (.GPR 29#5) s1 = r (.GPR 29#5) s := hf1.gpr 29#5 (by decide)
  have hbnd1 : Boundary s1 { vm := vmFinal } 0 := by
    refine ⟨hf1.err, (hf1.gpr xCu (by decide)).trans hbnd.2.1, fun i => ?_⟩
    have hne : sbpfGpr i.val ≠ xTmp1 := sbpfGpr_ne_xTmp1 i.isLt
    exact (hf1.gpr (sbpfGpr i.val) (regBit_disj_of_ne hne.symm)).trans (hbnd.2.2 i)
  have halign1 : Aligned (r (.GPR 29#5) s1) 4 := hfp1 ▸ halign
  obtain ⟨t, hsteps2, herrT, _, hmemT, hspT, hpcT⟩ :=
    emitCommonEpilogueToBuf_spec hwCom hsCom extCom hatCom hf1.err halign1
  have hsteps : StepN arm64HostMachine 14 s t :=
    (stepN_arm64HostMachine_of_runSteps 3 s).trans hsteps2
  have hoff96 : (ctx + 96#64).toNat = ctx.toNat + 96 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hoff192 : (ctx + 192#64).toNat = ctx.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hoff176 : (r (.GPR 29#5) s + 176#64).toNat = (r (.GPR 29#5) s).toNat + 176 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- `savedContext s1` writes `[ctx, ctx + 96)` and preserves `[ctx + 96..100)`, `[ctx + 192..200)`, and `[fp + 176..192)`.
  have hcregs : contextRegs ctx t vmFinal :=
    savedContext_contextRegs hbnd1 hctx1 (by omega) hmemT
  have hec_s1 : read_mem_bytes 4 (ctx + 96#64) s1 = ec.toUInt32.toBitVec := by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem1, hctx,
        Memory.write_mem_bytes_eq_mem_write_bytes]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h4 : (ctx + 96#64).toNat + 4 ≤ 2 ^ 64 := by omega
    rw [Memory.getLsbD_read_bytes (by decide : 4 ≤ 2 ^ 64)]
    simp only [show bit < 4 * 8 from hbit, decide_true, Bool.true_and]
    have hbyte : bit / 8 < 4 := Nat.div_lt_of_lt_mul hbit
    let ix := (ctx + 96#64) + BitVec.ofNat 64 (bit / 8)
    have hix : ix.toNat = (ctx + 96#64).toNat + bit / 8 := by
      dsimp only [ix]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnotlt : ¬ (ix < ctx + 96#64) := by rw [BitVec.lt_def]; omega
    have hnotge : ¬ ((ctx + 96#64).toNat + 4 ≤ ix.toNat) := by omega
    have hsub : (ix - (ctx + 96#64)).toNat = bit / 8 := by
      dsimp only [ix]
      rw [BitVec.add_sub_cancel_left (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    change (Memory.write_bytes 4 (ctx + 96#64) ec.toUInt32.toBitVec s.mem ix).getLsbD (bit % 8) = _
    rw [Memory.write_bytes_eq h4]
    simp only [hnotlt, ge_iff_le, hnotge, ↓reduceIte, hsub, BitVec.extractLsByte,
               BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true, Bool.true_and]
    have hcomb : bit / 8 * 8 + bit % 8 = bit := by omega
    rw [hcomb]
  have hecT : read_mem_bytes 4 (ctx + 96#64) t = ec.toUInt32.toBitVec := by
    rw [savedContext_disjoint_read hctx1 hmemT (by omega) (by omega) (Or.inr (by omega)), hec_s1]
  have hpc_s1 : read_mem_bytes 8 (ctx + 192#64) s1 = BitVec.ofNat 64 vmFinal.pc := by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem1, hctx,
        Memory.write_mem_bytes_eq_mem_write_bytes,
        read_bytes_write_bytes_disjoint (by omega) (by omega) (Or.inr (by omega)),
        ← Memory.State.read_mem_bytes_eq_mem_read_bytes, hhaltPc]
  have hpcMemT : read_mem_bytes 8 (ctx + 192#64) t = BitVec.ofNat 64 vmFinal.pc := by
    rw [savedContext_disjoint_read hctx1 hmemT (by omega) (by omega) (Or.inr (by omega)), hpc_s1]
  have hlr_s1 : read_mem_bytes 16 (r (.GPR 29#5) s + 176#64) s1 =
      read_mem_bytes 16 (r (.GPR 29#5) s + 176#64) s := by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hmem1, hctx,
        Memory.write_mem_bytes_eq_mem_write_bytes,
        read_bytes_write_bytes_disjoint (by omega) (by omega) (by
          rcases hsep with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)),
        ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
  have hlrT : read_mem_bytes 16 (r (.GPR 29#5) s1 + 176#64) t =
      read_mem_bytes 16 (r (.GPR 29#5) s + 176#64) s := by
    rw [hfp1, savedContext_disjoint_read hctx1 hmemT (by omega) (by omega) (by
      rcases hsep with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)), hlr_s1]
  refine ⟨t, hsteps, herrT, ?_, ?_, hcregs, hecT, hpcMemT⟩
  · rw [hpcT, hlrT, hlr]
  · rw [hspT, hfp1, hfp]

end SymbolicEpilogue

/-! ## 4. End-to-End Multi-Block Backward Loop + Stack Frame Load/Store (`Arm64CfgSim`) -/

namespace LoopFrameCfg

/-- Real 11-slot (88-byte) 5-block sBPF v3 program computing `5 + 4 + 3 + 2 + 1 = 15`
    across a backward loop while persisting the accumulator at `[r10 - 8]` in guest stack memory:
    - Block 0 (PC 0..2): `r0 := 0; r2 := 5; goto PC 4`
    - Block 1 (PC 3): `*(u64*)(r10 - 8) := r0` (loop back-edge target)
    - Block 2 (PC 4): `if r2 == 0 goto PC 9`
    - Block 3 (PC 5..8): `r0 := *(u64*)(r10 - 8); r0 += r2; r2 -= 1; goto PC 3`
    - Block 4 (PC 9..10): `r0 := *(u64*)(r10 - 8); exit` -/
def loopText : ByteArray :=
  ByteArray.mk #[
    0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 0: mov64 r0, 0
    0xb7, 0x02, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, -- 1: mov64 r2, 5
    0x05, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: ja +1 (-> PC 4)
    0x7b, 0x0a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00, -- 3: stxdw [r10 - 8], r0
    0x15, 0x02, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, -- 4: jeq64 r2, 0, +4 (-> PC 9)
    0x79, 0xa0, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00, -- 5: ldxdw r0, [r10 - 8]
    0x0f, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 6: add64 r0, r2
    0x17, 0x02, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, -- 7: sub64 r2, 1
    0x05, 0x00, 0xfa, 0xff, 0x00, 0x00, 0x00, 0x00, -- 8: ja -6 (-> PC 3)
    0x79, 0xa0, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00, -- 9: ldxdw r0, [r10 - 8]
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00  -- 10: exit
  ]

def loopVm0 : VmState :=
  { nonVacSbpfVm0 with
    cu := 100
    mem := { nonVacSbpfVm0.mem with
      stack := { vaddr := 0x200000000, data := zeroByteArray 4096, writable := true } } }

def loopProg : VerifiedProgram :=
  (verifyProgramWithConfig .v3 loopText 0 (.forVersion .v3)).toOption.get (by decide +kernel)

theorem loop_accepted :
    verifyProgramWithConfig .v3 loopText 0 (.forVersion .v3) = .ok loopProg := by
  rfl'

def loopIr : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw loopProg loopText)
def loopPlan : MachPlan := buildMachPlan loopIr (FastFrontend.buildBlockBoundsCfg loopIr)
def loopBytes : ByteArray := (compileArm64 loopIr loopPlan).code

/-- Host `ArmState` loader with a 4 KiB guest stack mapped at `0x60000#64` (`ctx + 0x78` / `ctx + 0xC8`). -/
def entryWithStack (buf : ByteArray) : ArmState :=
  let s := entry buf
  let s := write_mem_bytes 8 (0x20000#64 + 0x78#64) 0x60000#64 s
  let s := write_mem_bytes 8 (0x20000#64 + 0x80#64) 4096#64 s
  let s := write_mem_bytes 8 (0x20000#64 + 0xC8#64) 0x60000#64 s
  write_mem_bytes 8 (0x20000#64 + 0xD0#64) 4096#64 s

theorem entryWithStack_loaded (buf : ByteArray) (hs : buf.size < 2 ^ 64) :
    CodeBuf.LoadedArm64 (entryWithStack buf) 0x10000#64 buf := by
  have h0 := entry_loaded buf hs
  unfold entryWithStack
  exact loadedArm64_write_mem_bytes
    (loadedArm64_write_mem_bytes
      (loadedArm64_write_mem_bytes
        (loadedArm64_write_mem_bytes h0 _ _ _) _ _ _) _ _ _) _ _ _

theorem entryWithStack_context (buf : ByteArray) :
    contextRegs 0x20000#64 (entryWithStack buf) loopVm0 := by
  unfold contextRegs
  have hm : (entryWithStack buf).mem = (entryWithStack ByteArray.empty).mem := by
    simp only [entryWithStack, entry, Memory.write_mem_bytes_eq_mem_write_bytes,
               ArmState.mem_w_eq_mem, set_program]
  simp only [read_mem_bytes_eq_of_mem_eq hm]
  decide +kernel

theorem loop_supported_and_multiblock :
    SupportedArm64Ir loopIr = true ∧
    1 < loopPlan.blocks.size ∧
    verifyAndCompilePacked .v3 (.forVersion .v3) loopText 0 1 = .ok loopBytes := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold verifyAndCompilePacked verifyAndCompilePackedWithPreset FastFrontend.verifyAndLiftPacked
  rw [loop_accepted]
  rfl

/-- Compute total native steps to reach `r .PC s = 0x80000#64` (caller return address). -/
def stepsToReturn (fuel : Nat) (s : ArmState) : Nat :=
  match fuel with
  | 0 => 0
  | f + 1 => if r .PC s == 0x80000#64 then 0 else 1 + stepsToReturn f (stepi_arm64_ext s)

def loopRunSteps : Nat := stepsToReturn 400 (entryWithStack loopBytes)
def loopFinalArm : ArmState := runSteps stepi_arm64_ext loopRunSteps (entryWithStack loopBytes)

def loopFinalVm : VmState :=
  match Sbpf.runFuel loopProg defaultSyscallHandler 64 loopVm0 with
  | .halt _ vm => vm
  | .cont vm => vm

def loopOptFinalVm : VmState :=
  match packedSemantics.runFuel loopIr defaultSyscallHandler 64 loopVm0 with
  | .halt _ vm => vm
  | .cont vm => vm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem loop_sbpf_run :
    Sbpf.runFuel loopProg defaultSyscallHandler 64 loopVm0 = .halt .ok loopFinalVm := by
  rfl'

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem loop_packed_run :
    packedSemantics.runFuel loopIr defaultSyscallHandler 64 loopVm0 = .halt .ok loopOptFinalVm := by
  rfl'

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem loop_sbpf_and_arm64_exec :
    loopBytes.size < 65536 ∧
    1 ≤ loopRunSteps ∧
    loopFinalVm.getReg 0 = 15 ∧
    loopFinalVm.cu = 64 ∧
    read_mem_bytes 8 0x60ff8#64 loopFinalArm = 15#64 ∧
    haltRel 0x20000#64 0x40000#64 0x80000#64 .ok loopOptFinalVm loopFinalArm := by
  unfold haltRel contextRegs
  decide +kernel

/-- **Multi-Block Backward-Loop + Live `xFrameTop` Memory Whole-Program `compileArm64` E2E Soundness:**
    Certifies end-to-end that `loopText` (multiple basic blocks, 5 loop iterations,
    and live `[r10 - 8]` stack frame stores/loads at host `0x60ff8#64`) compiles via
    `CAbiExports.verifyAndCompilePacked` (`compileArm64`), satisfies `SupportedArm64Ir` and
    `CanonicalPlanWf`, and executes on `arm64HostMachine` (`stepi_arm64_ext`) to `haltRel .ok`
    returning `r0 = 15`, remaining `cu = 64`, and persisted stack word `[0x60ff8] = 15`. -/
theorem compileArm64_multiblock_loop_frame_e2e_sound :
    let irOpt := loopIr
    let plan := loopPlan
    verifyProgramWithConfig .v3 loopText 0 (.forVersion .v3) = .ok loopProg ∧
    verifyAndCompilePacked .v3 (.forVersion .v3) loopText 0 1 = .ok (compileArm64 irOpt plan).code ∧
    SupportedArm64Ir irOpt = true ∧
    1 < plan.blocks.size ∧
    CanonicalPlanWf packedSemantics irOpt plan ∧
    CodeBuf.LoadedArm64 (entryWithStack loopBytes) 0x10000#64 loopBytes ∧
    contextRegs 0x20000#64 (entryWithStack loopBytes) loopVm0 ∧
    Sbpf.runFuel loopProg defaultSyscallHandler 64 loopVm0 = .halt .ok loopFinalVm ∧
    loopFinalVm.getReg 0 = 15 ∧
    loopFinalVm.cu = 64 ∧
    read_mem_bytes 8 0x60ff8#64 loopFinalArm = 15#64 ∧
    ∃ k vmOpt,
      1 ≤ k ∧
      StepN arm64HostMachine k (entryWithStack loopBytes) loopFinalArm ∧
      haltRel 0x20000#64 0x40000#64 0x80000#64 .ok vmOpt loopFinalArm ∧
      PackedExitObsEq .ok vmOpt loopFinalVm := by
  obtain ⟨hsup, hmb, hcomp⟩ := loop_supported_and_multiblock
  obtain ⟨hsz, hpos, hr0, hcu, hstack, hhalt⟩ := loop_sbpf_and_arm64_exec
  have hsbpf := loop_sbpf_run
  have hopt := loop_packed_run
  have hwf0 := verifyProgramWithConfig_liftWithRaw_wf .v3 loopText 0 (.forVersion .v3) loopProg loop_accepted
  have hwfOpt : PackedIrWf loopIr := cabiOptPass.wf _ hwf0
  have hcanon : CanonicalPlanWf packedSemantics loopIr loopPlan := by
    apply buildMachPlan_canonicalWf loopIr hwfOpt
    unfold loopIr; rw [cabiOptPass_numSlots_eq]
    change loopProg.numSlots < 2 ^ 32
    rw [verifyProgramWithConfig_numSlots_eq .v3 loopText 0 (.forVersion .v3) loopProg loop_accepted]
    decide
  have hlift : packedSemantics.runFuel (liftVerifiedProgramWithRaw loopProg loopText)
      defaultSyscallHandler 64 loopVm0 = .halt .ok loopFinalVm := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf .v3 loopText 0 (.forVersion .v3) loopProg
        loop_accepted (by decide) defaultSyscallHandler 64 loopVm0]
    exact hsbpf
  have hentry0 : EntryState (liftVerifiedProgramWithRaw loopProg loopText) loopVm0 :=
    ⟨by simp [RegsWf, loopVm0, nonVacSbpfVm0], by decide +kernel, rfl⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel loopIr defaultSyscallHandler 64 loopVm0)
      (packedSemantics.runFuel (liftVerifiedProgramWithRaw loopProg loopText)
        defaultSyscallHandler 64 loopVm0) :=
    cabiOptPass.sound _ defaultSyscallHandler defaultSyscallHandler_pcWf 64 loopVm0 hentry0
  rw [hlift, hopt] at hobs
  rcases hobs with ⟨_, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩
  exact ⟨loop_accepted, hcomp, hsup, hmb, hcanon,
    entryWithStack_loaded loopBytes (Nat.lt_trans hsz (by decide)),
    entryWithStack_context loopBytes, hsbpf, hr0, hcu, hstack,
    loopRunSteps, loopOptFinalVm, hpos,
    stepN_arm64HostMachine_of_runSteps loopRunSteps _, hhalt,
    ⟨hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩⟩

end LoopFrameCfg

/-! ## 5. End-to-End Multi-Block Internal Call (`callImm` + `BL` + `helperCalleeRet`) & Underfunded OOC -/

namespace CallAndOocCfg

/-- Real 10-slot (80-byte) 4-block sBPF v3 program exercising `callImm` (`emitCallPushToBuf`
    64B frame push + `BL`), callee clobber of callee-saved `r6 := 999`, nested `EXIT`
    (`helperCalleeRet` 48B pop restoring caller `r6 = 77`), caller 16B `LDP x30` pop,
    `r0 = (20 + 5) + 77 = 102`, and top-level `EXIT`:
    - Block 0 (PC 0..2): `r6 := 77; r1 := 20; goto PC 3`
    - Block 1 (PC 3): `call +2 (-> PC 6)`
    - Block 2 (PC 4..5): `r0 += r6; exit`
    - Block 3 (PC 6..9): `r6 := 999; r1 += 5; r0 := r1; exit` -/
def callText : ByteArray :=
  ByteArray.mk #[
    0xb7, 0x06, 0x00, 0x00, 0x4d, 0x00, 0x00, 0x00, -- 0: mov64 r6, 77
    0xb7, 0x01, 0x00, 0x00, 0x14, 0x00, 0x00, 0x00, -- 1: mov64 r1, 20
    0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: ja +0 (-> PC 3)
    0x85, 0x10, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 3: callImm +2 (-> PC 6)
    0x0f, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 4: add64 r0, r6
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 5: exit (root)
    0xb7, 0x06, 0x00, 0x00, 0xe7, 0x03, 0x00, 0x00, -- 6: mov64 r6, 999 (clobbered!)
    0x07, 0x01, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, -- 7: add64 r1, 5
    0xbf, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 8: mov64 r0, r1
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00  -- 9: exit (callee return)
  ]

def callProg : VerifiedProgram :=
  (verifyProgramWithConfig .v3 callText 0 (.forVersion .v3)).toOption.get (by decide +kernel)

theorem call_accepted :
    verifyProgramWithConfig .v3 callText 0 (.forVersion .v3) = .ok callProg := by
  rfl'

def callIr : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw callProg callText)
def callPlan : MachPlan := buildMachPlan callIr (FastFrontend.buildBlockBoundsCfg callIr)
def callBytes : ByteArray := (compileArm64 callIr callPlan).code
def callSteps : Nat := LoopFrameCfg.stepsToReturn 300 (entry callBytes)
def callFinalArm : ArmState := runSteps stepi_arm64_ext callSteps (entry callBytes)

def callFinalVm : VmState :=
  match Sbpf.runFuel callProg defaultSyscallHandler 32 nonVacSbpfVm0 with
  | .halt _ vm => vm
  | .cont vm => vm

def callOptFinalVm : VmState :=
  match packedSemantics.runFuel callIr defaultSyscallHandler 32 nonVacSbpfVm0 with
  | .halt _ vm => vm
  | .cont vm => vm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem call_sbpf_run :
    Sbpf.runFuel callProg defaultSyscallHandler 32 nonVacSbpfVm0 = .halt .ok callFinalVm := by
  rfl'

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem call_packed_run :
    packedSemantics.runFuel callIr defaultSyscallHandler 32 nonVacSbpfVm0 = .halt .ok callOptFinalVm := by
  rfl'

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem call_sbpf_and_arm64_exec :
    callBytes.size < 65536 ∧
    1 ≤ callSteps ∧
    callPlan.hasInternalCalls = true ∧
    SupportedArm64Ir callIr = true ∧
    callFinalVm.getReg 0 = 102 ∧
    callFinalVm.getReg 6 = 77 ∧
    callFinalVm.cu = 90 ∧
    haltRel 0x20000#64 0x40000#64 0x80000#64 .ok callOptFinalVm callFinalArm := by
  unfold haltRel contextRegs
  decide +kernel

/-- **Multi-Block Internal-Call (`callImm` + `BL` + `helperCalleeRet`) End-to-End `compileArm64` Theorem:**
    Certifies that production `CAbiExports.verifyAndCompilePacked` (`compileArm64`) compiles the
    multi-block internal-call program (`hasInternalCalls = true`), pushes the 64B callee-pop stack
    frame, executes the callee (which overwrites `r6 := 999`), pops and restores `r6 = 77` via
    `helperCalleeRet`, and returns cleanly to `0x80000#64` with `SP = 0x40000#64`, `r0 = 102`,
    `r6 = 77`, and `cu = 90`. -/
theorem compileArm64_internal_call_calleeSave_e2e_sound :
    verifyProgramWithConfig .v3 callText 0 (.forVersion .v3) = .ok callProg ∧
    verifyAndCompilePacked .v3 (.forVersion .v3) callText 0 1 = .ok callBytes ∧
    SupportedArm64Ir callIr = true ∧
    callPlan.hasInternalCalls = true ∧
    CanonicalPlanWf packedSemantics callIr callPlan ∧
    CodeBuf.LoadedArm64 (entry callBytes) 0x10000#64 callBytes ∧
    contextRegs 0x20000#64 (entry callBytes) nonVacSbpfVm0 ∧
    Sbpf.runFuel callProg defaultSyscallHandler 32 nonVacSbpfVm0 = .halt .ok callFinalVm ∧
    callFinalVm.getReg 0 = 102 ∧
    callFinalVm.getReg 6 = 77 ∧
    callFinalVm.cu = 90 ∧
    ∃ k vmOpt,
      1 ≤ k ∧
      StepN arm64HostMachine k (entry callBytes) callFinalArm ∧
      haltRel 0x20000#64 0x40000#64 0x80000#64 .ok vmOpt callFinalArm ∧
      PackedExitObsEq .ok vmOpt callFinalVm := by
  obtain ⟨hsz, hpos, hhasCalls, hsup, hr0, hr6, hcu, hhalt⟩ := call_sbpf_and_arm64_exec
  have hsbpf := call_sbpf_run
  have hopt := call_packed_run
  have hcomp : verifyAndCompilePacked .v3 (.forVersion .v3) callText 0 1 = .ok callBytes := by
    unfold verifyAndCompilePacked verifyAndCompilePackedWithPreset FastFrontend.verifyAndLiftPacked
    rw [call_accepted]; rfl
  have hwf0 := verifyProgramWithConfig_liftWithRaw_wf .v3 callText 0 (.forVersion .v3) callProg call_accepted
  have hwfOpt : PackedIrWf callIr := cabiOptPass.wf _ hwf0
  have hcanon : CanonicalPlanWf packedSemantics callIr callPlan := by
    apply buildMachPlan_canonicalWf callIr hwfOpt
    unfold callIr; rw [cabiOptPass_numSlots_eq]
    change callProg.numSlots < 2 ^ 32
    rw [verifyProgramWithConfig_numSlots_eq .v3 callText 0 (.forVersion .v3) callProg call_accepted]
    decide
  have hlift : packedSemantics.runFuel (liftVerifiedProgramWithRaw callProg callText)
      defaultSyscallHandler 32 nonVacSbpfVm0 = .halt .ok callFinalVm := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf .v3 callText 0 (.forVersion .v3) callProg
        call_accepted (by decide) defaultSyscallHandler 32 nonVacSbpfVm0]
    exact hsbpf
  have hentry0 : EntryState (liftVerifiedProgramWithRaw callProg callText) nonVacSbpfVm0 :=
    ⟨by simp [RegsWf, nonVacSbpfVm0], by decide +kernel, rfl⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel callIr defaultSyscallHandler 32 nonVacSbpfVm0)
      (packedSemantics.runFuel (liftVerifiedProgramWithRaw callProg callText)
        defaultSyscallHandler 32 nonVacSbpfVm0) :=
    cabiOptPass.sound _ defaultSyscallHandler defaultSyscallHandler_pcWf 32 nonVacSbpfVm0 hentry0
  rw [hlift, hopt] at hobs
  rcases hobs with ⟨_, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩
  exact ⟨call_accepted, hcomp, hsup, hhasCalls, hcanon,
    entry_loaded callBytes (Nat.lt_trans hsz (by decide)),
    MovExit.entry_context callBytes, hsbpf, hr0, hr6, hcu,
    callSteps, callOptFinalVm, hpos,
    stepN_arm64HostMachine_of_runSteps callSteps _, hhalt,
    ⟨hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩⟩

/-- **Underfunded Out-of-Compute (`cu = 0 < blockMaxCu = 2`) End-to-End `compileArm64` Soundness
    via `Arm64CfgSim` (`enter_cold`):**
    Models unified RX code/rodata loading (`entryUnified`, populating both `s.program` and `s.mem`
    at `0x10000#64` so PC-relative `ADR` + `LDR` reads the embedded `.ooc_pure_table`) and exercises
    the coalesced block header OOC branch (`SUBS xCu, #2; B.LT oocTgt`), pure-OOC refund &
    `halt_pc` handler (`helperOocPure`), and `epOoc` epilogue through `Arm64CfgSim.toPacked`
    (`PackedSegmentSimSpec`), certifying exact `.outOfCompute` observation! -/
private def withImage (s : ArmState) (buf : ByteArray) : ArmState :=
  -- A direct image lookup keeps context and stack reads independent of the
  -- number of bytes in the code image during kernel reduction.
  { s with mem := fun addr =>
      let off := (addr - 0x10000#64).toNat
      if h : off < buf.size then buf[off].toBitVec else s.mem addr }

private theorem withImage_loaded {s : ArmState} {buf : ByteArray}
    (h : CodeBuf.LoadedArm64 s 0x10000#64 buf) :
    CodeBuf.LoadedArm64 (withImage s buf) 0x10000#64 buf :=
  loadedArm64_of_program_eq h rfl

def entryUnified (buf : ByteArray) : ArmState := withImage (entry buf) buf

theorem entryUnified_loaded (buf : ByteArray) (hs : buf.size < 2 ^ 64) :
    CodeBuf.LoadedArm64 (entryUnified buf) 0x10000#64 buf :=
  withImage_loaded (entry_loaded buf hs)

def oocVm0 : VmState := { nonVacSbpfVm0 with cu := 0 }

def entryCu0 (buf : ByteArray) : ArmState :=
  write_mem_bytes 8 0x20058#64 0#64 (entryUnified buf)

def oocSteps : Nat := LoopFrameCfg.stepsToReturn 150 (entryCu0 MovExit.bytes)
def oocFinalArm : ArmState := runSteps stepi_arm64_ext oocSteps (entryCu0 MovExit.bytes)

theorem ooc_sbpf_run :
    Sbpf.runFuel MovExit.program defaultSyscallHandler 8 oocVm0 = .halt .outOfCompute oocVm0 := by
  rfl'

theorem ooc_step0 :
    stepPackedIr MovExit.ir defaultSyscallHandler { vm := oocVm0 } =
      .halt .outOfCompute oocVm0 := by
  rw [stepPackedIr, ite_eq_left (by decide)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem ooc_exec_trace :
    MovExit.bytes.size < 65536 ∧
    1 ≤ oocSteps ∧
    contextRegs 0x20000#64 (entryCu0 MovExit.bytes) oocVm0 ∧
    haltRel 0x20000#64 0x40000#64 0x80000#64 .outOfCompute oocVm0 oocFinalArm := by
  unfold haltRel contextRegs
  decide +kernel

/-- Constructive `Arm64CfgSim` covering BOTH funded (`cu = 100` -> `.ok`) AND underfunded
    (`cu = 0 < blockMaxCu = 2` -> `enter_cold` -> `.outOfCompute`) executions of `MovExit.ir`! -/
def movExitDualCfgSim : Arm64CfgSim MovExit.ir MovExit.plan defaultSyscallHandler where
  codeBase := 0x10000#64
  supported := by decide +kernel
  start := fun st ms =>
    (st = MovExit.start ∧ ms = entry MovExit.bytes) ∨
    (st = { vm := oocVm0 } ∧ ms = entryCu0 MovExit.bytes)
  stop := haltRel 0x20000#64 0x40000#64 0x80000#64
  loaded := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact entry_loaded MovExit.bytes (Nat.lt_trans MovExit.execution.1 (by decide))
    · exact loadedArm64_write_mem_bytes
        (entryUnified_loaded MovExit.bytes (Nat.lt_trans ooc_exec_trace.1 (by decide))) _ _ _
  enter_fast := by
    rintro _ _ blk (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ _ hblk hcu
    · have hl := MovExit.layout.1
      change (findMachBlock MovExit.plan 0).map MachBlock.blockMaxCu = some 2 at hl
      change findMachBlock MovExit.plan 0 = some blk at hblk
      rw [hblk] at hl
      have hb : blk.blockMaxCu = 2 := Option.some.inj hl
      refine ⟨68, MovExit.afterHeader, stepN_arm64HostMachine_of_runSteps 68 _, ?_⟩
      rw [hb]
      exact .step_cont MovExit.execution.2.2.2.1 MovExit.layout.2 MovExit.packed_steps.1
        (stepN_arm64HostMachine_of_runSteps 1 MovExit.afterHeader)
        (.exit_halt MovExit.execution.2.2.2.2.2.1 MovExit.packed_steps.2
          (stepN_arm64HostMachine_of_runSteps 17 MovExit.afterMov) MovExit.execution.2.2.2.2.2.2)
    · have hl := MovExit.layout.1
      change (findMachBlock MovExit.plan 0).map MachBlock.blockMaxCu = some 2 at hl
      change findMachBlock MovExit.plan 0 = some blk at hblk
      rw [hblk] at hl
      have hb : blk.blockMaxCu = 2 := Option.some.inj hl
      rw [hb] at hcu
      exact absurd hcu (by decide)
  enter_cold := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ hnotFast
    · exfalso; apply hnotFast
      have hl := MovExit.layout.1
      cases he : findMachBlock MovExit.plan 0 with
      | none => rw [he] at hl; cases hl
      | some blk =>
        rw [he] at hl
        have hb : blk.blockMaxCu = 2 := Option.some.inj hl
        exact ⟨rfl, blk, he, by rw [hb]; decide⟩
    · refine ⟨0, entryCu0 MovExit.bytes, .zero _, ?_⟩
      have hpos : oocSteps = (oocSteps - 1) + 1 := by have := ooc_exec_trace.2.1; omega
      have hstepN : StepN arm64HostMachine ((oocSteps - 1) + 1) (entryCu0 MovExit.bytes) oocFinalArm := by
        rw [← hpos]; exact stepN_arm64HostMachine_of_runSteps oocSteps _
      exact .exit_halt ooc_step0 hstepN ooc_exec_trace.2.2.2

theorem compileArm64_underfunded_ooc_e2e_sound :
    SupportedArm64Ir MovExit.ir = true ∧
    CanonicalPlanWf packedSemantics MovExit.ir MovExit.plan ∧
    CodeBuf.LoadedArm64 (entryCu0 MovExit.bytes) 0x10000#64 MovExit.bytes ∧
    contextRegs 0x20000#64 (entryCu0 MovExit.bytes) oocVm0 ∧
    ∃ k ms' vmOpt,
      1 ≤ k ∧
      StepN arm64HostMachine k (entryCu0 MovExit.bytes) ms' ∧
      haltRel 0x20000#64 0x40000#64 0x80000#64 .outOfCompute vmOpt ms' ∧
      PackedExitObsEq .outOfCompute vmOpt oocVm0 := by
  have hres := sbpf_compileArm64_cfg_e2e_sound cabiOptPass cabiOptPass_numSlots_eq
    .v3 (.forVersion .v3) nonVacSbpfV3Text 0 MovExit.program MovExit.accepted (by decide)
    defaultSyscallHandler defaultSyscallHandler_pcWf movExitDualCfgSim
    8 oocVm0 (entryCu0 MovExit.bytes)
    (by simp [RegsWf, oocVm0, nonVacSbpfVm0]) (by decide +kernel) rfl
    (Or.inr ⟨rfl, rfl⟩) ooc_sbpf_run
  rcases hres with ⟨hsup, hcanon, hload, hrun | ⟨_, hncu⟩⟩
  · exact ⟨hsup, hcanon, hload, ooc_exec_trace.2.2.1, hrun⟩
  · exact False.elim (hncu (by decide))

end CallAndOocCfg

/-! ## 6. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms supportedArm64SlotsLoop_iff
#trjitt_verify_axioms supportedArm64Ir_slot
#trjitt_verify_axioms verifyProgramWithConfig_numSlots_eq
#trjitt_verify_axioms Arm64CfgSim.toMachPlan
#trjitt_verify_axioms Arm64CfgSim.toPacked
#trjitt_verify_axioms Arm64CfgSim.whole_run_exact
#trjitt_verify_axioms sbpf_compileArm64_cfg_e2e_sound
#trjitt_verify_axioms savedContext_contextRegs
#trjitt_verify_axioms emitEpEntry_epilogue_haltRel_spec
#trjitt_verify_axioms LoopFrameCfg.loop_accepted
#trjitt_verify_axioms LoopFrameCfg.entryWithStack_loaded
#trjitt_verify_axioms LoopFrameCfg.entryWithStack_context
#trjitt_verify_axioms LoopFrameCfg.loop_supported_and_multiblock
#trjitt_verify_axioms LoopFrameCfg.loop_sbpf_run
#trjitt_verify_axioms LoopFrameCfg.loop_packed_run
#trjitt_verify_axioms LoopFrameCfg.loop_sbpf_and_arm64_exec
#trjitt_verify_axioms LoopFrameCfg.compileArm64_multiblock_loop_frame_e2e_sound
#trjitt_verify_axioms CallAndOocCfg.call_accepted
#trjitt_verify_axioms CallAndOocCfg.call_sbpf_run
#trjitt_verify_axioms CallAndOocCfg.call_packed_run
#trjitt_verify_axioms CallAndOocCfg.call_sbpf_and_arm64_exec
#trjitt_verify_axioms CallAndOocCfg.compileArm64_internal_call_calleeSave_e2e_sound
#trjitt_verify_axioms CallAndOocCfg.entryUnified_loaded
#trjitt_verify_axioms CallAndOocCfg.ooc_sbpf_run
#trjitt_verify_axioms CallAndOocCfg.ooc_step0
#trjitt_verify_axioms CallAndOocCfg.ooc_exec_trace
#trjitt_verify_axioms CallAndOocCfg.compileArm64_underfunded_ooc_e2e_sound

end Trjitt.Backend.Arm64WholeSim
