import Trjitt.Backend.X64Machine
import Trjitt.Backend.Arm64MemCallProofs
import Trjitt.Backend.TargetCfgSim

/-! # Execution of the finalized x64 image in ZellicX86 -/

namespace Trjitt.Backend

open ZellicX86 Trjitt.Tactics.ZellicX86Sim

/-- Fix one environment throughout a trace. Keep the oracle cursor in
    the state so successive instructions consume consecutive answers. -/
structure X64Arch where
  profile : Profile
  oracle : Oracle
  quiet : QuietOracle oracle

namespace X64Arch

abbrev MachineState := State × Nat

def machine (a : X64Arch) : HostMachine MachineState where
  step s t := (ZellicX86.step a.profile s.1).runStream a.oracle s.2 = (.running t.1 none, t.2)

/-- No system calls or other observable events occur on this trace. -/
theorem steps_iff (a : X64Arch) (n : Nat) (s t : MachineState) :
    StepN a.machine n s t ↔
    ZellicX86.run a.profile a.oracle n s.1 s.2 = (.running t.1, [], t.2) := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | succ step _ ih =>
      simp only [machine] at step
      rw [ZellicX86.run, step]
      simp only [ih, Option.toList_none, List.nil_append]
  · induction n generalizing s with
    | zero =>
      rcases s with ⟨s,i⟩
      rcases t with ⟨t,j⟩
      simp only [ZellicX86.run, Prod.mk.injEq, Status.running.injEq]
      rintro ⟨rfl,_,rfl⟩
      exact .zero _
    | succ n ih =>
      rw [ZellicX86.run]
      cases he : (ZellicX86.step a.profile s.1).runStream a.oracle s.2 with
      | mk sr pos =>
        cases sr with
        | stopped => simp
        | running u evt =>
          cases evt <;> simp only [Option.toList_none, Option.toList_some, List.nil_append,
            List.cons_append, Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_implies]
          rintro ⟨hstat, hnil, hfin⟩
          refine .succ (ms₁ := (u,pos)) he (ih (u,pos) ?_)
          exact Prod.ext hstat (Prod.ext hnil hfin)

theorem of_execSteps (a : X64Arch) {s : State} {n : Nat} {P : State → Prop}
    (exec : ExecSteps a.profile n s P) (pos : Nat) :
    ∃ t, StepN a.machine n (s,pos) t ∧ P t.1 := by
  obtain ⟨t,i,hr,hp⟩ := exec a.oracle a.quiet pos
  exact ⟨(t,i), (a.steps_iff _ _ _).mpr hr, hp⟩

#trjitt_verify_axioms steps_iff
#trjitt_verify_axioms of_execSteps

end X64Arch

namespace X64Target

open Trjitt.Sbpf Trjitt.EndToEnd Trjitt.CAbiExports
open X64Machine X64Emit Arm64MemCallProofs.MovExit

def arch : X64Arch := ⟨zellicBaseProfile,mkQuietOracle false,fun _ _ => rfl⟩

def image := compileX64 ir plan

def ctx := (nonVacSbpfVm0.regs.toList ++ [100,255]).foldl ColdOp.pushU64LE ByteArray.empty

def initial : X64Arch.MachineState := (loadImage image.code ctx ByteArray.empty,0)

def matchesReturn (vm : VmState) (s : State) : Bool :=
  s.cpu.rip == x64RetAddr && s.cpu.gpr.rsp == x64StackInitSp.add 8 &&
  readZellicU64LE s.proc.mm.mem x64CtxBase == vm.getReg 0 &&
  readZellicU64LE s.proc.mm.mem (x64CtxBase.add 88) == vm.cu.toUInt64 &&
  readZellicU64LE s.proc.mm.mem (x64CtxBase.add 96) == ExitCode.ok.toUInt32.toUInt64 &&
  readZellicU64LE s.proc.mm.mem (x64CtxBase.add 192) == vm.pc.toUInt64

def checkReturn (vm : VmState) : Status × List Event × Nat → Bool
  | (.running t, [], _) => matchesReturn vm t
  | _ => false

theorem steps_of_check (n : Nat) (s : X64Arch.MachineState) (vm : VmState)
    (h : checkReturn vm (ZellicX86.run arch.profile arch.oracle n s.1 s.2) = true) :
    ∃ t, StepN arch.machine n s t ∧ matchesReturn vm t.1 = true := by
  unfold checkReturn at h
  split at h
  · rename_i t pos hr
    exact ⟨(t,pos), (arch.steps_iff _ _ _).mpr hr, h⟩
  · contradiction

#trjitt_verify_axioms steps_of_check

end X64Target

end Trjitt.Backend

namespace Trjitt.Backend.X64Target

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.EndToEnd Trjitt.CAbiExports
open X64Machine X64Emit Arm64MemCallProofs.MovExit

/-- Test the block in isolation. The epilogue label is bound at the
    end of the block. The debit succeeds, so the OOC edge is not taken. -/
def hotBlock :=
  let e : EmitState :=
    { cb := {}, targets := mkFixedTargets 2, targetOffs := Array.replicate 23 0
      faultDescs := #[], faultStubs := #[], exitStubs := #[], coldDeopts := #[] }
  let b := emitX64Block ir plan e 0 plan.blocks[0]! none (some e.targets.coldOocBase)
    .plain none none
  let linked := b.markTargetHere b.targets.epilogueCommon
  finalizeX64CodeBuf linked.cb linked.targetOffs linked.targets.pcTable

def hotEntry : X64Arch.MachineState :=
  let s := loadImage hotBlock.1 ByteArray.empty ByteArray.empty
  let regs := { s.cpu.gpr with
    rdi := (nonVacSbpfVm0.getReg 1).toBitVec, r15 := nonVacSbpfVm0.cu.toBitVec }
  ({ s with cpu := { s.cpu with gpr := regs } },0)

/-- ABI register assignments at entry to emitX64EpilogueCommon. -/
def atEpilogue (s : State) (vm : VmState) : Prop :=
  s.cpu.rip = x64CodeBase.add hotBlock.1.size ∧
  s.cpu.gpr.rbx = (vm.getReg 0).toBitVec ∧ s.cpu.gpr.r15 = vm.cu.toBitVec ∧
  s.cpu.gpr.rax = ExitCode.ok.toUInt32.toUInt64.toBitVec ∧
  s.cpu.gpr.rcx = BitVec.ofNat 64 vm.pc

def ranBlock : Status × List Event × Nat → Bool
  | (.running t, [], _) =>
    t.cpu.rip == x64CodeBase.add hotBlock.1.size &&
    t.cpu.gpr.rbx == (result.getReg 0).toBitVec && t.cpu.gpr.r15 == result.cu.toBitVec &&
    t.cpu.gpr.rax == ExitCode.ok.toUInt32.toUInt64.toBitVec && t.cpu.gpr.rcx == BitVec.ofNat 64 result.pc
  | _ => false

def blockRun := ZellicX86.run arch.profile arch.oracle 6 hotEntry.1 hotEntry.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem block_trace : ranBlock blockRun = true := by decide +kernel

theorem block_steps :
    ∃ t, StepN arch.machine 6 hotEntry t ∧ atEpilogue t.1 result := by
  have h := block_trace
  unfold ranBlock at h
  split at h
  · rename_i t pos hr
    refine ⟨(t,pos), (arch.steps_iff _ _ _).mpr hr, ?_⟩
    simpa only [atEpilogue, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
  · contradiction

private theorem compiled_of_accepted (prog : VerifiedProgram)
    (h : verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3) = .ok prog) :
    let p := cabiOptPass.run (liftVerifiedProgramWithRaw prog nonVacSbpfV3Text)
    verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 2 =
      .ok (compileX64 p (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p))).code := by
  unfold verifyAndCompilePacked verifyAndCompilePackedWithPreset FastFrontend.verifyAndLiftPacked
  rw [h]
  rfl

theorem compiled : verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 2 =
    .ok image.code := compiled_of_accepted program accepted

#trjitt_verify_axioms block_trace
#trjitt_verify_axioms block_steps
#trjitt_verify_axioms compiled_of_accepted
#trjitt_verify_axioms compiled

end Trjitt.Backend.X64Target
