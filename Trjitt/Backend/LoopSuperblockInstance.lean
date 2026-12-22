import Trjitt.CAbiExports
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.LoopSuperblockProofs

/-! A loop that the production pipeline selects and unrolls, with the
    theorems of `LoopSuperblockProofs` instantiated on it and compared with
    direct evaluation of `packedSemantics`. -/

namespace Trjitt.Backend.LoopSuperblock.Instance

open Trjitt.Ir Trjitt.Sbpf Trjitt.CAbiExports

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
  unrollLoopSuperblock_guest selected shape.1 _ at_head rfl funded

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
  rcases unrollLoopSuperblock_self (sys := defaultSyscallHandler) selected shape.1 at_head rfl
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

/-! ## A two-block loop with a probed window -/

namespace Pair

/-- `r2 := 4; do { r3 := *(u64*)r1; if (r3 == 0) break; r0 += r3; r2 += -1 } while (r2 != 0); exit`.
    The header `[1, 3)` loads through a window on `r1`. Its child is `[3, 6)`. -/
def text : ByteArray :=
  ByteArray.mk #[
    0xb7, 0x02, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, -- 0: mov64 r2, 4
    0x79, 0x13, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: ldxdw r3, [r1 + 0]
    0x15, 0x03, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: jeq r3, 0, +3 (-> PC 6)
    0x0f, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: add64 r0, r3
    0x07, 0x02, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, -- 4: add64 r2, -1
    0x55, 0x02, 0xfb, 0xff, 0x00, 0x00, 0x00, 0x00, -- 5: jne r2, 0, -5 (-> PC 1)
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00  -- 6: exit
  ]

def prog : VerifiedProgram :=
  (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.get (by decide +kernel)

def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
def block : MachBlock := plan.blocks[1]!
def childBlock : MachBlock := plan.blocks[2]!
def kind : SliceKind := WindowEdges.firstKind block
def loop : Plan := (select? ir block kind plan.blocks[2]?).get (by decide +kernel)
def tail : Tail := loop.second.get (by decide +kernel)

def guard : WindowGuardPlan :=
  match kind with
  | .guarded1 g => g
  | _ => default

theorem selected : select? ir block kind plan.blocks[2]? = some loop :=
  (Option.some_get _).symm

theorem paired : loop.second = some tail :=
  (Option.some_get _).symm

theorem shape :
    kind = .guarded1 guard ∧ guard.baseReg = 1 ∧ loop.unroll = false ∧ loop.first.pc = 2 ∧
    loop.first.target = 6 ∧ tail.pc = 5 ∧ tail.target = 1 ∧ block.startPc = 1 ∧
    block.endPc = 3 ∧ block.blockMaxCu = 2 ∧ childBlock.endPc = 6 ∧ childBlock.blockMaxCu = 3 := by
  decide +kernel

theorem guards : Guards kind guard := by
  rw [shape.1]
  rfl

theorem child_eq : plan.blocks[2]? = some childBlock := by
  have sz : 2 < plan.blocks.size := by decide +kernel
  rw [Array.getElem?_eq_getElem sz]
  unfold childBlock
  rw [getElem!_pos plan.blocks 2 sz]

/-- The header with `r1` at a mapped word holding `1`, `r2 = 4` and 100 units. -/
def head : PackedIrState :=
  { vm := { regs := #[0, 0x400000000, 4, 0, 0, 0, 0, 0, 0, 0, 0], pc := 1, cu := 100,
            frames := #[],
            mem := { canonicalEmptyGuestMem .v3 with
              input := { vaddr := 0x400000000, data := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0],
                         writable := true } } } }

theorem at_head : head.vm.pc = block.startPc.toNat := by
  decide +kernel

def after (n : Nat) : VmState :=
  match packedSemantics.runState ir defaultSyscallHandler n head with
  | .halt _ vm => vm
  | .cont vm => vm

set_option maxRecDepth 65536 in
theorem run_header :
    packedSemantics.runState ir defaultSyscallHandler 2 head = .halt .outOfCompute (after 2) := by
  rfl'

set_option maxRecDepth 65536 in
theorem run_round :
    packedSemantics.runState ir defaultSyscallHandler 5 head = .halt .outOfCompute (after 5) := by
  rfl'

theorem after_facts :
    (after 2).pc = 3 ∧ (after 2).cu = 98 ∧ (after 5).pc = 1 ∧ (after 5).cu = 95 ∧
      (after 5).getReg 0 = 1 ∧ (after 5).getReg 2 = 3 := by
  decide +kernel

/-- **The two-block theorem agrees with evaluation.** The header passes
    and falls into its child, the child passes and returns to the header,
    five units in all, with both windows cleared and the probed base
    register unchanged. Evaluation refutes every other outcome. -/
theorem round :
    ∃ m e, Paired ir block kind plan.blocks[2]? loop tail childBlock ∧
      Pass ir defaultSyscallHandler (Interior kind (guarded kind)) loop.first 2 head m ∧
      m.vm = after 2 ∧
      Pass ir defaultSyscallHandler (Interior kind false) tail 3 m e ∧ e.vm = after 5 ∧
      e.vm.pc = 1 ∧ e.vm.cu = 95 ∧ e.win0 = none ∧ e.win1 = none ∧
      e.vm.getReg guard.baseReg = head.vm.getReg guard.baseReg := by
  obtain ⟨c, pairing, header, child⟩ :=
    pairLoopSuperblock_guest selected paired defaultSyscallHandler at_head rfl
  have ce : c = childBlock := Option.some.inj (pairing.child.symm.trans child_eq)
  subst ce
  have cost : block.blockMaxCu.toNat = 2 := by decide +kernel
  have ccost : childBlock.blockMaxCu.toNat = 3 := by decide +kernel
  rw [cost] at header child
  rw [ccost] at child
  rcases header.funded (by decide +kernel) with ⟨m, pass, _⟩ | ⟨n, code, vm, small, halt⟩
  · have h := pass.trip.run 0
    rw [Nat.add_zero, run_header, PackedSemantics.runState] at h
    have mv : m.vm = after 2 := by
      injection h with _ hv
      exact hv.symm
    have mpc : m.vm.pc = block.endPc.toNat := by
      rw [mv]
      decide +kernel
    have mcu : ((3 : Nat) : Int) ≤ m.vm.cu.toInt := by
      rw [mv]
      decide +kernel
    rcases (child m pass mpc).funded mcu with ⟨e, pass2, _⟩ | ⟨n, code, vm, small, halt⟩
    · have h2 := pass2.trip.run 0
      have h1 := pass.trip.run 3
      rw [Nat.add_zero] at h2
      rw [h2, PackedSemantics.runState, show (2 + 3 : Nat) = 5 from rfl, run_round] at h1
      have ev : e.vm = after 5 := by
        injection h1 with _ hv
        exact hv.symm
      have base := ((select_spec selected).1.chain.window pass guards).1
      have base2 := (pairing.chain.window pass2 guards).1
      refine ⟨m, e, pairing, pass, mv, pass2, ev, ?_, ?_, pass2.win0, pass2.win1,
        base2.trans base⟩
      · rw [ev]
        exact after_facts.2.2.1
      · rw [ev]
        exact after_facts.2.2.2.1
    · exfalso
      have h1 := pass.trip.run (n + ((2 - n) + 1))
      rw [halt.run, show 2 + (n + (2 - n + 1)) = 5 by omega, run_round] at h1
      injection h1 with hc _
      rcases halt.code with rfl | rfl <;> cases hc
  · exfalso
    have h := halt.run (1 - n)
    rw [show n + (1 - n + 1) = 2 by omega, run_header] at h
    injection h with hc _
    rcases halt.code with rfl | rfl <;> cases hc

#trjitt_verify_axioms selected
#trjitt_verify_axioms round

end Pair

end Trjitt.Backend.LoopSuperblock.Instance
