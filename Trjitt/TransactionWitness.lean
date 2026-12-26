import Trjitt.ExportsTransaction

/-!
# A program that keeps its frame in an account

    0: add64 r10, -64     2: stxdw [r10-8], r1     4: exit
    1: mov64 r1, 7        3: ldxdw r0, [r10-8]

A program of version 1 moves `r10` itself. This one is started with `r10` above an account that is still copy-on-write, and stores through it.
`moved_run_x64`, `moved_run_arm64`: the image the C interface returns, from either pipeline, returns 7, and the caller finds the word in the account, wherever the
host keeps its memory. The hypotheses left are the placement and the size of the image.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved.Moved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.SvmSyscalls
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64ProgramWitness (TxStarts)

def text : ByteArray := ⟨#[
  0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff, 0xb7, 0x01, 0, 0, 7, 0, 0, 0, 0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
  0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem accepted : (verifyProgramWithConfig .v1 text 0 (.forVersion .v1)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v1 text 0 (.forVersion .v1)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v1 text 0 (.forVersion .v1) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def T : Text := ⟨.v1, .forVersion .v1, text, 0, prog, verified, targetConfigWf_forVersion .v1, by decide +kernel⟩

/-- An account of 64 zero bytes at `0x400002000`; stack, heap and input are empty. -/
def mem : GuestMem :=
  { canonicalStackGuestMem .v1 0 with extRegions := #[{ vaddr := 0x400002000, data := ⟨Array.replicate 64 0⟩, writable := true }] }

/-- `r10` is 64 bytes above the account's end. -/
def start (cu : Int64) : VmState :=
  { regs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400002080], pc := 0, cu := cu, frames := #[], mem := mem }

theorem starts (cu : Int64) (hu : 0 ≤ cu.toInt ∧ cu.toInt < 2 ^ 62) : TxStarts (liftVerifiedProgramWithRaw T.prog T.text) (start cu) := by
  have hz : (start cu).mem.stack.data.size = 0 := canonicalStackGuestMem_stack_size .v1 0
  have he : (start cu).mem.extRegions.size = 1 := rfl
  have one : ∀ {i}, i < (start cu).mem.extRegions.size → i = 0 := fun h => by omega
  have h64 : ((start cu).mem.extRegions[0]!).data.size = 64 := by show (mem.extRegions[0]!).data.size = 64; decide +kernel
  have ha : ((start cu).mem.extRegions[0]!).vaddr.toNat = 0x400002000 := by show (mem.extRegions[0]!).vaddr.toNat = _; decide +kernel
  refine ⟨⟨by show 11 ≤ 11; omega, by show 0 = (liftVerifiedProgramWithRaw T.prog T.text).entryPc; decide +kernel, rfl⟩,
    { rodata := fun h => ?_, low := ?_, ro := rfl, stack := rfl, heap := rfl, input := rfl, size := fun rid => ?_, count := by omega
      extLen := fun i hi => ?_, sorted := fun i j h1 h2 => ?_, nowrap := fun i hi => ?_, apart := fun i hi rid => ?_ }, hu, fun h => ?_⟩
  · exact absurd h (by decide +kernel)
  · show (0x100000000 : UInt64).toNat + 0 ≤ _; decide
  · cases rid with
    | stack => show (start cu).mem.stack.data.size ≤ _; omega
    | rodata => exact Nat.zero_le _
    | heap => exact Nat.zero_le _
    | input => exact Nat.zero_le _
  · obtain rfl := one hi; omega
  · have := one h2; omega
  · obtain rfl := one hi; omega
  · obtain rfl := one hi
    unfold guestDisjoint
    rw [ha]
    cases rid with
    | stack => right; show (0x200000000 : UInt64).toNat + (start cu).mem.stack.data.size ≤ _; rw [hz]; decide
    | rodata => right; show (0x100000000 : UInt64).toNat + 0 ≤ _; decide
    | heap => right; show (0x300000000 : UInt64).toNat + 0 ≤ _; decide
    | input => right; show (0x400000000 : UInt64).toNat + 0 ≤ _; decide
  · exact absurd h (by decide +kernel)

/-- The program returned 7 for 5 units and left the word at the end of the account. -/
def Stored : StepOutcome → Bool
  | .halt .ok vm => vm.getReg 0 == 7 && vm.cu == 995 && vm.mem.extRegions.size == 1 &&
      vm.mem.extRegions[0]!.data.data == Array.replicate 56 0 ++ #[7, 0, 0, 0, 0, 0, 0, 0]
  | _ => false

theorem guest_run : Stored (Sbpf.runFuel T.prog (solanaBuiltinSyscallHandler { vm := .forVersion .v1 }) 10 (start 1000)) = true := by decide +kernel

/-- What the guest's run ends in. -/
theorem guest_end : ∃ vmF : VmState, vmF.getReg 0 = 7 ∧ vmF.cu = 995 ∧ vmF.mem.extRegions.size = 1 ∧
    vmF.mem.extRegions[0]!.data.data = Array.replicate 56 0 ++ #[7, 0, 0, 0, 0, 0, 0, 0] ∧
    Sbpf.runFuel T.prog (solanaBuiltinSyscallHandler { vm := .forVersion .v1 }) 10 (start 1000) = .halt .ok vmF := by
  have g := guest_run
  cases h : Sbpf.runFuel T.prog (solanaBuiltinSyscallHandler { vm := .forVersion .v1 }) 10 (start 1000) with
  | cont vm => rw [h] at g; cases g
  | halt code vmF =>
    rw [h] at g
    cases code <;> first
      | cases g
      | (simp only [Stored, Bool.and_eq_true, beq_iff_eq] at g; exact ⟨vmF, g.1.1.1, g.1.1.2, g.1.2, g.2, rfl⟩)

section
variable (o : OptPreset) (order : Array UInt32)

/-- **On x86-64**, for every placement. -/
theorem moved_run_x64 (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (arch : X64Arch)
    {P : X64EntryLive.TxPlacement} (hP : P.Wf T.cfg (start 1000).mem) (hsize : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < P.codeLen) (pos : Nat) :
    ∃ vmF : VmState, vmF.getReg 0 = 7 ∧ vmF.cu = 995 ∧ vmF.mem.extRegions.size = 1 ∧ vmF.mem.extRegions[0]!.data.data = Array.replicate 56 0 ++ #[7, 0, 0, 0, 0, 0, 0, 0] ∧
      X64ProgramWitness.TxRunsMemAt arch P .v1 (compileFor 2 order (T.ir o) (planFor (T.ir o))).code (solanaBuiltin_memorySyscalls { vm := .forVersion .v1 })
        (start 1000) .ok vmF pos := by
  obtain ⟨vmF, h1, h2, h3, h4, h⟩ := guest_end
  exact ⟨vmF, h1, h2, h3, h4, T.tx_runs o order _ (solanaBuiltin_targetWf _) hcode arch hP (fun _ => X64OpSimCall.builtin_answers _) hsize (starts 1000 (by decide)) pos h⟩

theorem builtin {p : Prop} : p → MemSyscalls.BuiltinMem (solanaBuiltinSyscallHandler { vm := .forVersion .v1 }) := fun _ => ⟨_, rfl, MemSyscalls.builtin_answers _⟩

/-- **On ARM64**, for every placement. -/
theorem moved_run_arm64 (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0)
    (hP : P.Wf (compileFor 1 order (T.ir o) (planFor (T.ir o))).code T.cfg (start 1000).mem) :
    ∃ vmF : VmState, vmF.getReg 0 = 7 ∧ vmF.cu = 995 ∧ vmF.mem.extRegions.size = 1 ∧ vmF.mem.extRegions[0]!.data.data = Array.replicate 56 0 ++ #[7, 0, 0, 0, 0, 0, 0, 0] ∧
      Arm64ProgramWitness.TxRunsMemAt P .v1 (compileFor 1 order (T.ir o) (planFor (T.ir o))).code (solanaBuiltin_memorySyscalls { vm := .forVersion .v1 }) builtin ra
        (start 1000) .ok vmF := by
  obtain ⟨vmF, h1, h2, h3, h4, h⟩ := guest_end
  exact ⟨vmF, h1, h2, h3, h4, T.tx_runs_arm64 o order _ (solanaBuiltin_targetWf _) ra builtin hcode hP (starts 1000 (by decide)) h⟩

/-- Such placements exist, with images that ask the host for memory system calls and with images that answer them. -/
theorem placed_x64 (b : Bool) : X64EntryLive.TxPlacement.Wf { X64EntryLive.txPlacement 64 (start 1000).mem fun _ => true with answers := b } T.cfg (start 1000).mem :=
  (X64EntryLive.txPlacement_wf (cfg := T.cfg) T.hcfg.callDepth_lt (starts 1000 (by decide)).mem _).answering b

end

#trjitt_verify_axioms guest_run
#trjitt_verify_axioms moved_run_x64
#trjitt_verify_axioms moved_run_arm64
#trjitt_verify_axioms placed_x64

end Trjitt.ExportsProved.Moved
