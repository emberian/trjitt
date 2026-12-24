import Trjitt.Backend.X64TxEntry
import Trjitt.Backend.X64ProgramWitness

/-!
# Compiled programs on a transaction

`checked_tx_run_mem_at`: a covered program runs as the guest does on memory with contents: a read-only
image, a heap, an input buffer and mapped accounts, some of them copy-on-write (`TxMem`), wherever the host keeps it (`TxPlacement.Wf`).
The syscalls may write that memory (`MemorySyscalls`), and where the placement lets the image answer the memory system calls itself,
they answer those as the built-in ones do (`AnswersMem`). The host exists (`memoryHost`), and so does the C call (`txEntry_call`).
After `ok` the C caller finds the guest's final memory, the accounts included (`X64ProgramMem.HostReads`).
`TxRunsMem` is the statement for the placement `txPlacement`, which serves every transaction.

`X64TxRunUniversal` has the theorems about verified programs.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

/-- **The states a program may start in**: a transaction's memory, at the program's entry with no frame open. Where the version fixes the
    frames, the guest stack is writable and covers them from `r10` up; other programs may have any stack and any `r10`. The other
    registers and all contents are free. -/
structure TxStarts (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : TxMem ir.version vm.mem
  stack : ir.version.manualStackFrameBump = false → StackOk ir.version ir.cfg vm

/-- What the runtime sets up: a writable stack of the configured size, and `r10` on top of the first frame. -/
structure TxBegins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : TxMem ir.version vm.mem
  size  : vm.mem.stack.data.size = ir.cfg.maxCallDepth * ir.cfg.stackFrameSize
  stack : vm.mem.stack.writable = true
  r10   : vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64

theorem TxBegins.starts {ir : PackedIrProg} {vm : VmState} (S : TxBegins ir vm) (hcfg : TargetConfigWf ir.cfg)
    (small : ir.cfg.maxCallDepth * ir.cfg.stackFrameSize < 2 ^ 32) : TxStarts ir vm := by
  refine ⟨S.entry, S.mem, fun hv => ⟨S.stack, by rw [S.size]; exact small, ?_⟩⟩
  have hF := hcfg.frameSize_lt
  have eF : ir.cfg.stackFrameSize.toUInt64.toNat = ir.cfg.stackFrameSize := by
    show ir.cfg.stackFrameSize % 2 ^ 64 = _; omega
  have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
  have h10 : (vm.getReg 10).toNat = 0x200000000 + ir.cfg.stackFrameSize := by
    rw [S.r10, UInt64.toNat_add, eF, show (0x200000000 : UInt64).toNat = 0x200000000 from rfl]; omega
  have hb : (callFrameBump ir.version ir.cfg).toNat = ir.cfg.stackFrameSize := by
    unfold callFrameBump; rw [hv, hcfg.noGaps]; exact eF
  obtain ⟨d, hd⟩ : ∃ d, ir.cfg.maxCallDepth = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hcfg.callDepth_pos).symm⟩
  have hm : maxFrameIdx ir.cfg = d := by unfold maxFrameIdx; omega
  have hs : (d + 1) * ir.cfg.stackFrameSize = d * ir.cfg.stackFrameSize + ir.cfg.stackFrameSize := Nat.succ_mul _ _
  constructor
  · rw [eb, h10]; omega
  · rw [eb, h10, hb, hm, S.size, hd, hs]; omega
  · rw [eb, S.size]; omega

/-- **The image runs as the guest does**, called where the placement `P` has it, on the memory of a transaction. It returns to the C caller
    with the exit code, meter, halt pc and result of the guest's run, and after `ok` the guest's final memory is in the caller's hands: the
    stack, the heap, the input and every mapped account. Or the step bound of `code`'s run ran out first. The placement
    says where everything is, what the region table shows and which accounts are still copy-on-write when the image is called. -/
def TxRunsMemAt (arch : X64Arch) (P : TxPlacement) (ver : Version) (img : ByteArray) {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    (vm : VmState) (code : ExitCode) (vmF : VmState) (pos : Nat) : Prop :=
  (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
    StepN (arch.oracleMachine (memoryHost ver arch.profile (oracleEnv P.toX64Abi) hsys)) k ((txEntry P img vm, pos), .of vm) m' ∧
    Observed P.toX64Abi code vmF m'.1.1 ∧ (code = .ok → X64ProgramMem.HostReads P.toX64Abi vmF.mem m'.1.1)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- `TxRunsMemAt` for the image of a plan, in the placement that serves every transaction. `cow` says which writable accounts are still
    copy-on-write when the image is called. -/
def TxRunsMem (arch : X64Arch) (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool)
    (vm : VmState) (code : ExitCode) (vmF : VmState) (pos : Nat) : Prop :=
  TxRunsMemAt arch (txPlacement ir.cfg.maxCallDepth vm.mem cow) ir.version (compileX64 ir plan).code hsys vm code vmF pos

/-- **Every covered program, on every transaction, in every placement with room for the image**. -/
theorem checked_tx_run_mem_at {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (hC : X64ProgramSim.Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf ir.cfg vm.mem) (hmem : P.answers = true → AnswersMem sys ir.cfg) (hsize : (compileX64 ir plan).code.size < P.codeLen)
    (S : TxStarts ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ir.version (compileX64 ir plan).code hsys vm code vmF pos := by
  have hA := txEntry_call (prof := arch.profile) S.mem hP hsize
  have X : Setting arch P.toX64Abi ir plan fast (memoryHost ir.version arch.profile (oracleEnv P.toX64Abi) hsys) :=
    ⟨hC.1, memoryHost_serves _ _ _ hsys, hwf, hA.wf, hA.room, hA.pre.env.imgFits, hmem⟩
  exact Or.imp_left (fun ⟨k, m', h1, h2, h3, h4⟩ => ⟨k, m', h1, h2, h3, fun e => (h4 e).1⟩) (program_run_mem X (brokes X hC.2) (ridesAll X (brokes X hC.2)) fuel (m := ((_, pos), .of vm)) S.entry
    (fun h => S.stack (hC.1.fixed h).fixed) rfl hA hrun)

theorem checked_tx_run_mem {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (hC : X64ProgramSim.Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i)
    (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxStarts ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    TxRunsMem arch ir plan hsys cow vm code vmF pos :=
  checked_tx_run_mem_at hC arch hsys hwf fuel (txPlacement_wf hC.1.wf.callDepth_lt S.mem cow) txPlacement_asks hsize S pos hrun

/-- What an optimizer pass keeps of a run is all of it that the caller sees. -/
theorem TxRunsMemAt.congr {arch : X64Arch} {P : TxPlacement} {ver : Version} {img : ByteArray} {sys : SyscallHandler} {hsys : MemorySyscalls sys}
    {vm vmF vmF' : VmState} {code : ExitCode} {pos : Nat} (h : TxRunsMemAt arch P ver img hsys vm code vmF pos) (hpc : vmF'.pc = vmF.pc)
    (hcu : vmF'.cu = vmF.cu) (hm : vmF'.mem = vmF.mem) (hr : code = .ok → vmF'.getReg 0 = vmF.getReg 0) : TxRunsMemAt arch P ver img hsys vm code vmF' pos := by
  rcases h with ⟨k, m', h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨k, m', h1, h2, ⟨h3.1.clean, h3.1.exit, h3.1.abort, by rw [hcu]; exact h3.1.cu, by rw [hpc]; exact h3.1.haltPc, fun e => by rw [hr e]; exact h3.1.r0 e⟩,
      fun e => by rw [hm]; exact h3.2 e⟩
  · exact .inr ⟨h1, by rw [hcu]; exact h2⟩

#trjitt_verify_axioms TxBegins.starts
#trjitt_verify_axioms checked_tx_run_mem_at
#trjitt_verify_axioms checked_tx_run_mem

end Trjitt.Backend.X64ProgramWitness
