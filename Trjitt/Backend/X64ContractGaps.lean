import Trjitt.Backend.X64LiftedRun

/-!
# The edges of the backend contract

What the contract keeps out, each with a witness that the clause is needed:

* `scribble_excluded`: a register-only handler that halts and changes `r10`.
* `gapped_excluded`: a program whose indirect call returns to a slot that starts no block. No `Covered` describes it.
* `depth_gap`: a configuration of call depth 0, whose stack does not hold its first frame.

Programs the universal theorem applies to: `dead_verified`, whose indirect calls are all dead code, `half_verified`, entered in the middle of
an `lddw`, and `dipped_verified`, whose frame pointer is outside the stack across a syscall.
-/

namespace Trjitt.Backend.X64ContractGaps

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64PlannerCover

/-! ## 1. Handlers -/

/-- A syscall that aborts and leaves 1 in `r10`. -/
def scribble : SyscallHandler := fun _ vm => .halt .syscallAbort { vm with regs := (Array.range 11).map fun i => if i = 10 then 1 else vm.regs[i]! }

/-- **A handler that halts may not change `r10`**, register-only or not. -/
theorem scribble_excluded : RegisterSyscalls scribble ∧ ¬ TargetSyscallWf scribble := by
  refine ⟨⟨fun _ _ => ⟨by decide, rfl⟩, fun _ vm1 vm2 hr hc => ⟨rfl, fun i hi => ?_, hc⟩⟩, fun h => ?_⟩
  · have key : ∀ vm : VmState, ((Array.range 11).map fun j => if j = 10 then (1 : UInt64) else vm.regs[j]!)[i]! = if i = 10 then 1 else vm.regs[i]! := fun vm => by
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, Array.getElem_range]
    rw [key, key]
    split
    · rfl
    · exact hr i hi
  · have := h.haltFp (hash := 0) (st := { (default : VmState) with regs := Array.replicate 11 0 }) (by simp [RegsWf]) rfl
    revert this
    decide +kernel

/-! ## 2. Programs -/

/-- `callx r1; exit`, v3, with slot 0 as the only leader. -/
def gapped : PackedIrProg :=
  let ops : List IrOpView := [.callReg 1, .exit]
  { version := .v3, cfg := .forVersion .v3, entryPc := 0, numSlots := 2
    slots := ops.foldl (fun b op => writeU64LE (writeU64LE (b ++ zeroByteArray 16) b.size op.encodeSlot.1) (b.size + 8) op.encodeSlot.2) .empty
    leaders := (BitSet.empty 2).set 0
    rawText := ⟨#[0x8d, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩ }

theorem gapped_facts : gapped.isLeader 1 = false ∧ gapped.getSlot 0 = .callReg 1 := by decide +kernel

/-- **A program whose indirect call returns to no block start** is no `TargetIrWf`, and the check of indirect calls fails on it. -/
theorem gapped_excluded : ¬ TargetIrWf gapped ∧ midB gapped (planOf gapped) (certTable gapped (planOf gapped)) = false := by
  refine ⟨fun wf => ?_, by decide +kernel⟩
  have h := (wf.text ⟨0, 1, by decide, gapped_facts.2⟩).calls 0 (by decide) (by rw [gapped_facts.2]; rfl)
  unfold afterB at h
  rw [show gapped.isLeader (0 + 1) = false from gapped_facts.1, show decide (0 + 1 = gapped.numSlots) = false by decide] at h
  cases h

/-- **A configuration without call depth has no stack for its first frame.** -/
theorem depth_gap (ver : Version) (cfg : AgaveConfig) (h0 : cfg.maxCallDepth = 0) (hF : 0 < cfg.stackFrameSize) (hS : cfg.stackFrameSize < 2 ^ 31) :
    ¬ StackCovers ver cfg 0x200000000 (cfg.maxCallDepth * cfg.stackFrameSize) (0x200000000 + cfg.stackFrameSize.toUInt64) := fun h => by
  have h1 := h.low
  have h2 := h.high
  rw [h0, Nat.zero_mul] at h2
  omega

/-! ## 3. Verified programs -/

theorem toOption_some {α ε : Type} (x : Except ε α) (h : x.toOption.isSome = true) : x = .ok (x.toOption.get h) := by
  cases x with
  | ok p => rfl
  | error e => cases h

/-- `0: exit; 1: callx r1; 2: exit`, entered at slot 0. -/
def deadText : ByteArray := ⟨#[0x95, 0, 0, 0, 0, 0, 0, 0, 0x8d, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem dead_ok : (verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3)).toOption.isSome = true := by decide +kernel
def deadProg : VerifiedProgram := (verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3)).toOption.get dead_ok
def dead : PackedIrProg := liftVerifiedProgramWithRaw deadProg deadText

/-- The planner drops the block of the indirect call, which has no entry in the call table, and `MidOk` fails. -/
theorem dead_pruned : (planOf dead).hasCallReg = true ∧ ¬ CallxLive dead (planOf dead) ∧ ¬ MidOk dead (planOf dead) := by
  have h : (planOf dead).hasCallReg = true ∧ (Reach.mask dead (FastFrontend.buildBlockBoundsCfg dead)).isSome = true ∧ dead.numSlots = 3 ∧
      dead.isLeader 1 = true ∧ ((List.range (planOf dead).blocks.size).all fun i => (planOf dead).blocks[i]!.startPc.toNat != 1) = true := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun hx => by (rw [hx.2] at h2; cases h2), fun M => ?_⟩
  obtain ⟨id, hid, -, -, hs, -⟩ := M.targets.leader 1 (by rw [h3]; decide) h4
  have hid : id < (planOf dead).blocks.size := by rw [MachPlanSliceProofs.ofPlan_headers_size] at hid; exact hid
  rw [MachPlanSliceProofs.ofPlan_block _ id hid, MachPlanSliceProofs.localBlock_startPc] at hs
  have := List.all_eq_true.mp h5 id (List.mem_range.mpr hid)
  rw [hs] at this; cases this

/-- **An indirect call in dead code** is no obstacle: the guest never comes to it. -/
theorem dead_verified : verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3) = .ok deadProg := toOption_some _ dead_ok

/-- `lddw r0, 7; exit`, entered at slot 1, the second half of the `lddw`. -/
def halfText : ByteArray := ⟨#[0x18, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem half_ok : (verifyProgramWithConfig .v0 halfText 1 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def halfProg : VerifiedProgram := (verifyProgramWithConfig .v0 halfText 1 (.forVersion .v0)).toOption.get half_ok
def half : PackedIrProg := liftVerifiedProgramWithRaw halfProg halfText

/-- **An entry at an empty slot passes the verifier.** `lifted_universal_run` holds for it by way of `X64EmptyEntry`. -/
theorem half_verified : verifyProgramWithConfig .v0 halfText 1 (.forVersion .v0) = .ok halfProg ∧ (half.getSlot half.entryPc == .empty) = true :=
  ⟨toOption_some _ half_ok, by decide +kernel⟩

/-- A v1 program that takes `r10` below the stack, calls a syscall there, and uses its frame when it is back:

      0: add64 r10, -8192   2: add64 r10, 8192    4: ldxdw r0, [r10-8]
      1: syscall 0xabcd     3: stxdw [r10-8], r1  5: exit -/
def dippedText : ByteArray := ⟨#[
  0x07, 0x0a, 0, 0, 0x00, 0xe0, 0xff, 0xff, 0x85, 0, 0, 0, 0xcd, 0xab, 0, 0, 0x07, 0x0a, 0, 0, 0x00, 0x20, 0, 0,
  0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0, 0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem dipped_ok : (verifyProgramWithConfig .v1 dippedText 0 (.forVersion .v1)).toOption.isSome = true := by decide +kernel
def dippedProg : VerifiedProgram := (verifyProgramWithConfig .v1 dippedText 0 (.forVersion .v1)).toOption.get dipped_ok
def dipped : PackedIrProg := liftVerifiedProgramWithRaw dippedProg dippedText

/-- **It passes the verifier**, moves `r10` in front of a syscall, and is not `FrameSafe`. `lifted_universal_run` holds for it. -/
theorem dipped_verified : verifyProgramWithConfig .v1 dippedText 0 (.forVersion .v1) = .ok dippedProg ∧
    dipped.getSlot 0 = .alu64Imm .add 10 (-8192) ∧ dipped.getSlot 1 = .callSyscall 0xabcd ∧ ¬ Trjitt.Ir.FrameSafe dipped :=
  ⟨toOption_some _ dipped_ok, by decide +kernel, by decide +kernel, fun h => by
    have h1 := h.fixed
    rw [show dipped.version = .v1 by decide +kernel] at h1
    cases h1⟩

#trjitt_verify_axioms scribble_excluded
#trjitt_verify_axioms gapped_excluded
#trjitt_verify_axioms depth_gap
#trjitt_verify_axioms dead_pruned
#trjitt_verify_axioms dead_verified
#trjitt_verify_axioms half_verified
#trjitt_verify_axioms dipped_verified

end Trjitt.Backend.X64ContractGaps
