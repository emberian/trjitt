import Trjitt.Backend.TextImage
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.LoopSuperblockProofs

/-! A loop that the production pipeline selects and unrolls, with the
    theorems of `LoopSuperblockProofs` instantiated on it and compared with
    direct evaluation of `packedSemantics`. -/

namespace Trjitt.Backend.LoopSuperblock.Instance

open Trjitt.Ir Trjitt.Sbpf

/-- `r1 := 10; do { r0 += r1; r1 += -1 } while (r1 != 0); exit`.
    The loop is the block `[1, 4)`. -/
def text : ByteArray :=
  ByteArray.mk #[
    0xb7, 0x01, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, -- 0: mov64 r1, 10
    0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: add64 r0, r1
    0x07, 0x01, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, -- 2: add64 r1, -1
    0x55, 0x01, 0xfd, 0xff, 0x00, 0x00, 0x00, 0x00, -- 3: jne r1, 0, -3 (-> PC 1)
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00  -- 4: exit
  ]

def prog : VerifiedProgram :=
  (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.get (by decide +kernel)

def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
def block : MachBlock := plan.blocks[1]!
def kind : SliceKind := WindowEdges.firstKind block

/-- The selection `emitX64Block` makes for this block. -/
def loop : Plan := (select? ir block kind plan.blocks[2]?).get (by decide +kernel)

theorem selected : select? ir block kind plan.blocks[2]? = some loop :=
  (Option.some_get _).symm

theorem shape :
    loop.unroll = true ∧ loop.second.isNone = true ∧ loop.first.pc = 3 ∧ loop.first.target = 1 ∧
    block.startPc = 1 ∧ block.endPc = 4 ∧ block.blockMaxCu = 3 ∧ guarded kind = false ∧
    ir.getSlot 1 = .alu64Reg .add 0 1 ∧ ir.getSlot 2 = .alu64Imm .add 1 (-1) ∧
    ir.getSlot 3 = .jcc64Imm .ne 1 (-3) 0 := by
  decide +kernel

/-- The loop head after `r1 := 10`, holding 100 units. -/
def head : PackedIrState :=
  { vm := { regs := #[0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0], pc := 1, cu := 100, frames := #[],
            mem := canonicalEmptyGuestMem .v3 } }

theorem funded : (threshold block.blockMaxCu).toNat ≤ head.vm.cu.toInt := by
  decide +kernel

theorem at_head : head.vm.pc = block.startPc.toNat := by
  decide +kernel

/-- The guest decomposition on this loop. -/
theorem batch :
    Batch ir defaultSyscallHandler (Interior kind (guarded kind)) loop.first block.startPc.toNat
      block.endPc.toNat block.blockMaxCu.toNat copies.length head :=
  unrollLoopSuperblock_guest selected _ at_head rfl funded

/-- The state `n` units of fuel after the head, by direct evaluation. -/
def after (n : Nat) : VmState :=
  match packedSemantics.runState ir defaultSyscallHandler n head with
  | .halt _ vm => vm
  | .cont vm => vm

theorem after_copies : ∀ j : Fin 4, (after ((j.val + 1) * 3)).pc = 1 := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem run_batch :
    packedSemantics.runState ir defaultSyscallHandler 12 head = .halt .outOfCompute (after 12) := by
  rfl'

theorem after_batch :
    (after 12).pc = 1 ∧ (after 12).cu = 88 ∧ (after 12).getReg 0 = 34 ∧
      (after 12).getReg 1 = 6 := by
  decide +kernel

/-- **The headline theorem agrees with evaluation.** Of the three outcomes
    `unrollLoopSuperblock_self` allows, evaluation refutes the early exit and
    the fault, and the remaining one is the evaluated state: four copies,
    twelve units, back at the head with `r0 = 10 + 9 + 8 + 7`. -/
theorem four_copies :
    ∃ e, Trip packedSemantics ir defaultSyscallHandler 12 12 head e ∧ e.vm = after 12 ∧
      e.vm.pc = 1 ∧ e.vm.cu = 88 ∧ e.vm.getReg 0 = 34 ∧ e.vm.getReg 1 = 6 := by
  have cost : block.blockMaxCu.toNat = 3 := by decide +kernel
  have stop : block.endPc.toNat = 4 := by decide +kernel
  rcases unrollLoopSuperblock_self (sys := defaultSyscallHandler) selected at_head rfl
      funded with
    ⟨e, _, _, _, _, trip⟩ | ⟨j, e, _, lt, _, pc, _, trip⟩ |
    ⟨j, m, code, vm, _, _, lt, less, _, _, why, _, run⟩
  · rw [cost] at trip
    have whole : Trip packedSemantics ir defaultSyscallHandler 12 12 head e := trip
    have h := whole.run 0
    rw [Nat.add_zero, run_batch, PackedSemantics.runState] at h
    have same : e.vm = after 12 := by
      injection h with _ hv
      exact hv.symm
    refine ⟨e, whole, same, ?_⟩
    rw [same]
    exact after_batch
  · exfalso
    rw [cost] at trip
    rw [stop] at pc
    have h := trip.run 0
    rw [Nat.add_zero] at h
    have ev := after_copies ⟨j, lt⟩
    have same : after ((j + 1) * 3) = e.vm := by
      unfold after
      rw [h, PackedSemantics.runState]
    rw [same, pc] at ev
    exact absurd ev (by decide)
  · exfalso
    rw [cost] at run less
    have small : j < 4 := lt
    have h := run (11 - (j * 3 + m))
    rw [show j * 3 + (m + (11 - (j * 3 + m) + 1)) = 12 by omega, run_batch] at h
    injection h with hc _
    rcases why with rfl | rfl <;> cases hc

#trjitt_verify_axioms selected
#trjitt_verify_axioms batch
#trjitt_verify_axioms four_copies

end Trjitt.Backend.LoopSuperblock.Instance
