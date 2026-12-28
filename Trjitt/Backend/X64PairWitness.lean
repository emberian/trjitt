import Trjitt.Backend.X64TxRunUniversal

/-!
# A compiled pair of stores into a copy-on-write account

      0: lddw r2, 0x0807060504030201     3: stxdw [r1], r2       5: mov64 r0, 0
      2: mov64 r3, 7                     4: stxdw [r1+8], r3     6: exit

The full pipeline makes the two stores one `winStorePair64` behind a window check (`paired`). `pair_run`: compiled and run on x86-64 with `r1` at
an account that is still copy-on-write, the image returns `ok`, and the C caller finds both words behind the pointer the account table holds
after the run. The only hypothesis left bounds the size of the image.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

namespace Pair

set_option maxRecDepth 8192

def text : ByteArray := ByteArray.mk #[
  0x18, 0x02, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04,
  0x00, 0x00, 0x00, 0x00, 0x05, 0x06, 0x07, 0x08,
  0xb7, 0x03, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00,
  0x7b, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x31, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- The two stores are one macro. -/
theorem paired : ir.getSlot 3 = .macroOp .winStorePair64 2 2 2 0 2 3 0 0 0 := by decide +kernel

/-- An account of sixteen zero bytes at `0x400002000`, a stack, an empty input and an empty heap. -/
def mem : GuestMem :=
  { canonicalStackGuestMem .v0 262144 with
    extRegions := #[{ vaddr := 0x400002000, data := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, writable := true }] }

/-- `r1` points at the account. -/
def start (cu : Int64) : VmState :=
  { regs := #[0, 0x400002000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := cu, frames := #[], mem := mem }

theorem begins (cu : Int64) (hu : 0 ≤ cu.toInt ∧ cu.toInt < 2 ^ 62) : TxBegins (liftVerifiedProgramWithRaw prog text) (start cu) := by
  have hz : (start cu).mem.stack.data.size = 262144 := canonicalStackGuestMem_stack_size .v0 262144
  have he : (start cu).mem.extRegions.size = 1 := rfl
  have one : ∀ {i}, i < (start cu).mem.extRegions.size → i = 0 := fun h => by omega
  refine ⟨⟨by show 11 ≤ 11; omega, by show 0 = (liftVerifiedProgramWithRaw prog text).entryPc; decide +kernel, rfl⟩,
    { rodata := fun h => ?_, low := ?_, ro := rfl, stack := rfl, heap := rfl, input := rfl, size := fun rid => ?_, count := by omega
      extLen := fun i hi => ?_, sorted := fun i j h1 h2 => ?_, nowrap := fun i hi => ?_, apart := fun i hi rid => ?_ }, hu, ?_, rfl, ?_⟩
  · exact absurd h (by decide +kernel)
  · show (0x100000000 : UInt64).toNat + 0 ≤ _; decide
  · cases rid with
    | stack => show (start cu).mem.stack.data.size ≤ _; omega
    | rodata => exact Nat.zero_le _
    | heap => exact Nat.zero_le _
    | input => exact Nat.zero_le _
  · obtain rfl := one hi; show 16 ≤ _; omega
  · have := one h2; omega
  · obtain rfl := one hi; show (0x400002000 : UInt64).toNat + 16 ≤ _; decide
  · obtain rfl := one hi
    unfold guestDisjoint
    cases rid with
    | stack => right; show (0x200000000 : UInt64).toNat + (start cu).mem.stack.data.size ≤ (0x400002000 : UInt64).toNat; rw [hz]; decide
    | rodata => right; show (0x100000000 : UInt64).toNat + 0 ≤ (0x400002000 : UInt64).toNat; decide
    | heap => right; show (0x300000000 : UInt64).toNat + 0 ≤ (0x400002000 : UInt64).toNat; decide
    | input => right; show (0x400000000 : UInt64).toNat + 0 ≤ (0x400002000 : UInt64).toNat; decide
  · rw [hz]; decide +kernel
  · show (0x200001000 : UInt64) = _; decide +kernel

theorem starts (cu : Int64) (hu : 0 ≤ cu.toInt ∧ cu.toInt < 2 ^ 62) : TxStarts (liftVerifiedProgramWithRaw prog text) (start cu) :=
  (begins cu hu).starts (by rw [show (liftVerifiedProgramWithRaw prog text).cfg = .forVersion .v0 by decide +kernel]; exact targetConfigWf_forVersion .v0) (by decide +kernel)

/-- The program returned 0 for 6 units and left both words in the account. -/
def Stored : StepOutcome → Bool
  | .halt .ok vm => vm.getReg 0 == 0 && vm.cu == 994 && vm.mem.extRegions.size == 1 &&
      vm.mem.extRegions[0]!.data.data == #[1, 2, 3, 4, 5, 6, 7, 8, 7, 0, 0, 0, 0, 0, 0, 0]
  | _ => false

theorem guest_run : Stored (Sbpf.runFuel prog (solanaBuiltinSyscallHandler { vm := .forVersion .v0 }) 10 (start 1000)) = true := by decide +kernel

/-- **The image stores the pair into the account**, which was copy-on-write, and the C caller finds it there. -/
theorem pair_run (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (arch : X64Arch) (pos : Nat) :
    ∃ vmF : VmState, vmF.getReg 0 = 0 ∧ vmF.cu = 994 ∧ vmF.mem.extRegions.size = 1 ∧
      vmF.mem.extRegions[0]!.data.data = #[1, 2, 3, 4, 5, 6, 7, 8, 7, 0, 0, 0, 0, 0, 0, 0] ∧
      TxRunsMem arch ir plan (solanaBuiltin_memorySyscalls { vm := .forVersion .v0 }) (fun _ => true) (start 1000) .ok vmF pos := by
  have g := guest_run
  cases h : Sbpf.runFuel prog (solanaBuiltinSyscallHandler { vm := .forVersion .v0 }) 10 (start 1000) with
  | cont vm => rw [h] at g; cases g
  | halt code vmF =>
    rw [h] at g
    cases code <;> first
      | cases g
      | (simp only [Stored, Bool.and_eq_true, beq_iff_eq] at g
         exact ⟨vmF, g.1.1.1, g.1.1.2, g.1.2, g.2, full_solana_run_mem verified (targetConfigWf_forVersion .v0) (by decide +kernel) rfl hcode arch _ _ 10 (starts 1000 (by decide)) pos h⟩)

/-! ## A pair the shared stepper does not serve

      0: stxdw [r1], r2      2: jle r2, r3, 4     4: mov64 r0, r2
      1: stxdw [r1+8], r3    3: mov64 r2, r3      5: exit

The branch becomes a conditional move, whose price depends on its verdict, so the pool has no words for the slice or its block. The emitter writes
both out without guards, with the pair taken apart. -/

def text2 : ByteArray := ByteArray.mk #[
  0x7b, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x31, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xbd, 0x32, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xbf, 0x32, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xbf, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem accepted2 : (verifyProgramWithConfig .v0 text2 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def ir2 : PackedIrProg :=
  FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw ((verifyProgramWithConfig .v0 text2 0 (.forVersion .v0)).toOption.get accepted2) text2)

/-- Neither the slice `[0, 4)` nor its block has words, so the emitter writes both out. -/
theorem unguarded : ir2.getSlot 0 = .macroOp .winStorePair64 2 2 2 0 2 3 0 0 0 ∧ runTakes ir2 0 4 0 = false ∧ runTakes ir2 0 4 4 = false := by decide +kernel

#trjitt_verify_axioms unguarded
#trjitt_verify_axioms paired
#trjitt_verify_axioms guest_run
#trjitt_verify_axioms pair_run

end Pair

end Trjitt.Backend.X64ProgramWitness
