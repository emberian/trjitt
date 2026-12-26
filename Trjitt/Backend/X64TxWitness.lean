import Trjitt.Backend.X64TxRunUniversal

/-!
# A compiled copy into a copy-on-write account

`Copy.copy_run`: a program that copies eight bytes of the input into an account with `sol_memcpy_` and reads them back,
compiled and run on x86-64. The account is still copy-on-write when the image is called. The kernel computes the
guest's run; the only hypothesis left bounds the size of the image.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

namespace Copy

/-- `mov64 r2, r1; lddw r1, 0x400002000; mov64 r3, 8; syscall sol_memcpy_; lddw r1, 0x400002000; ldxdw r0, [r1]; exit` -/
def text : ByteArray := ByteArray.mk #[
  0xbf, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x18, 0x01, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00,
  0xb7, 0x03, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
  0x85, 0x00, 0x00, 0x00, 0xa3, 0xc4, 0x7c, 0x71,
  0x18, 0x01, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00,
  0x79, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text

/-- Eight bytes of input, an account of eight zero bytes at `0x400002000`, a stack and an empty heap. -/
def mem : GuestMem :=
  { canonicalStackGuestMem .v0 262144 with
    input := { vaddr := 0x400000000, data := ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩, writable := true }
    extRegions := #[{ vaddr := 0x400002000, data := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, writable := true }] }

def start (cu : Int64) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := cu, frames := #[], mem := mem }

theorem begins (cu : Int64) (hu : 0 ≤ cu.toInt ∧ cu.toInt < 2 ^ 62) : TxBegins ir (start cu) := by
  have hz : (start cu).mem.stack.data.size = 262144 := canonicalStackGuestMem_stack_size .v0 262144
  have he : (start cu).mem.extRegions.size = 1 := rfl
  have one : ∀ {i}, i < (start cu).mem.extRegions.size → i = 0 := fun h => by omega
  refine ⟨⟨by show 11 ≤ 11; omega, by show 0 = ir.entryPc; decide +kernel, rfl⟩,
    { rodata := fun h => ?_, low := ?_, ro := rfl, stack := rfl, heap := rfl, input := rfl, size := fun rid => ?_, count := by omega
      extLen := fun i hi => ?_, sorted := fun i j h1 h2 => ?_, nowrap := fun i hi => ?_, apart := fun i hi rid => ?_ }, hu, ?_, rfl, ?_⟩
  · exact absurd h (by decide +kernel)
  · show (0x100000000 : UInt64).toNat + 0 ≤ _; decide
  · cases rid with
    | stack => show (start cu).mem.stack.data.size ≤ _; omega
    | rodata => exact Nat.zero_le _
    | heap => exact Nat.zero_le _
    | input => show 8 ≤ _; omega
  · obtain rfl := one hi; show 8 ≤ _; omega
  · have := one h2; omega
  · obtain rfl := one hi; show (0x400002000 : UInt64).toNat + 8 ≤ _; decide
  · obtain rfl := one hi
    unfold guestDisjoint
    cases rid with
    | stack => right; show (0x200000000 : UInt64).toNat + (start cu).mem.stack.data.size ≤ (0x400002000 : UInt64).toNat; rw [hz]; decide
    | rodata => right; show (0x100000000 : UInt64).toNat + 0 ≤ (0x400002000 : UInt64).toNat; decide
    | heap => right; show (0x300000000 : UInt64).toNat + 0 ≤ (0x400002000 : UInt64).toNat; decide
    | input => right; show (0x400000000 : UInt64).toNat + 8 ≤ (0x400002000 : UInt64).toNat; decide
  · rw [hz]; decide +kernel
  · show (0x200001000 : UInt64) = _; decide +kernel

theorem starts (cu : Int64) (hu : 0 ≤ cu.toInt ∧ cu.toInt < 2 ^ 62) : TxStarts ir (start cu) :=
  (begins cu hu).starts (by rw [show ir.cfg = .forVersion .v0 by decide +kernel]; exact targetConfigWf_forVersion .v0) (by decide +kernel)

/-- The program returned the input's eight bytes as a word, for 17 units, and left them in the account. -/
def Copied : StepOutcome → Bool
  | .halt .ok vm => vm.getReg 0 == 0x0807060504030201 && vm.cu == 983 && vm.mem.extRegions.size == 1 && vm.mem.extRegions[0]!.data.data == #[1, 2, 3, 4, 5, 6, 7, 8]
  | _ => false

/-- What the guest computes: the input, read back from the account. -/
theorem guest_run : Copied (Sbpf.runFuel prog (solanaBuiltinSyscallHandler { vm := .forVersion .v0 }) 10 (start 1000)) = true := by decide +kernel

/-- `solana_tx_run_mem` for the program under another name, so that the kernel compares no two images. -/
theorem run_of {q : PackedIrProg} (e : q = liftVerifiedProgramWithRaw prog text) (hcode : 3 * (compileX64 q (X64PlannerCover.planOf q)).code.size < 2 ^ 31)
    (arch : X64Arch) (pos : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxStarts q vm)
    (h : Sbpf.runFuel prog (solanaBuiltinSyscallHandler { vm := .forVersion .v0 }) 10 vm = .halt code vmF) :
    TxRunsMem arch q (X64PlannerCover.planOf q) (solanaBuiltin_memorySyscalls { vm := .forVersion .v0 }) (fun _ => true) vm code vmF pos :=
  solana_tx_run_mem verified (targetConfigWf_forVersion .v0) (by decide +kernel) e hcode arch _ _ 10 (e ▸ S) pos h

/-- **The image copies the input into the account**, which was copy-on-write, and returns what it reads there. The C caller finds the
    eight bytes behind the pointer the account table holds after the run. -/
theorem copy_run (hcode : 3 * (compileX64 ir (X64PlannerCover.planOf ir)).code.size < 2 ^ 31) (arch : X64Arch) (pos : Nat) :
    ∃ vmF : VmState, vmF.getReg 0 = 0x0807060504030201 ∧ vmF.cu = 983 ∧ vmF.mem.extRegions.size = 1 ∧
      vmF.mem.extRegions[0]!.data.data = #[1, 2, 3, 4, 5, 6, 7, 8] ∧
      TxRunsMem arch ir (X64PlannerCover.planOf ir) (solanaBuiltin_memorySyscalls { vm := .forVersion .v0 }) (fun _ => true) (start 1000) .ok vmF pos := by
  have g := guest_run
  cases h : Sbpf.runFuel prog (solanaBuiltinSyscallHandler { vm := .forVersion .v0 }) 10 (start 1000) with
  | cont vm => rw [h] at g; cases g
  | halt code vmF =>
    rw [h] at g
    cases code <;> first
      | cases g
      | (simp only [Copied, Bool.and_eq_true, beq_iff_eq] at g
         exact ⟨vmF, g.1.1.1, g.1.1.2, g.1.2, g.2, run_of (q := ir) rfl hcode arch pos (starts 1000 (by decide)) h⟩)

#trjitt_verify_axioms guest_run
#trjitt_verify_axioms copy_run

end Copy

end Trjitt.Backend.X64ProgramWitness
