import Trjitt.Backend.X64ColdMidCall
import Trjitt.Backend.X64ProgramWitness

/-!
# A plan with indirect calls and slots in the middle of a block

`targetsOk`: the premise `TargetsOk` of `callReg_mid` holds of a planned program with three slots in the middle of its blocks. `path3`:
from slot 3 the guest runs to the block at slot 4 over instructions `mid_run` covers. The program is written slot by slot: the kernel
does not evaluate the front end's leader set of a program with indirect calls.
-/

namespace Trjitt.Backend.X64ColdMidWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Backend Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdSim

set_option maxRecDepth 8192

/-- `callx r2; exit; mov64 r0, 1; ja +0; add64 r0, 2; div64 r0, r1; exit`, as the program's text. -/
def text : ByteArray := ByteArray.mk #[
  0x8d, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 0: callx r2
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: exit
  0xb7, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, -- 2: mov64 r0, 1
  0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: ja +0
  0x07, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 4: add64 r0, 2
  0x3f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 5: div64 r0, r1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 6: exit

abbrev acfg : AgaveConfig := { AgaveConfig.forVersion .v0 with enableStackFrameGaps := false }

def slotBytes (o : IrOpView) : List UInt8 :=
  let r := o.encodeSlot
  (List.range 8).map (fun i => (r.1 >>> (8 * i.toUInt64)).toUInt8) ++ (List.range 8).map (fun i => (r.2 >>> (8 * i.toUInt64)).toUInt8)

/-- Blocks at 0, 1, 2 and 4: slots 3, 5 and 6 are in the middle of a block. -/
def ir : PackedIrProg :=
  { (default : PackedIrProg) with
    version := .v0, cfg := acfg, entryPc := 0, numSlots := 7, rawText := text
    slots := ByteArray.mk (([IrOpView.callReg 2, .exit, .alu64Imm .mov 0 1, .ja 0, .alu64Imm .add 0 2, .alu64Reg .div 0 1, .exit].flatMap slotBytes).toArray)
    leaders := ⟨7, ByteArray.mk #[0x17]⟩ }

def plan : MachPlan := buildMachPlan ir { (default : CfgSummary) with hasCallReg := true }

theorem shape : ir.numSlots = 7 ∧ plan.hasCallReg = true ∧ (drvInp plan).targets.size = 7 ∧ (drvInp plan).headers.size = 4 ∧
    (List.range 7).map ir.isLeader = [true, true, true, false, true, false, false] ∧
    (List.range 7).map (fun k => (drvInp plan).targets[k]!) =
      [1, 2, 3, X64Stream.midBase + 3, 4, X64Stream.midBase + 5, X64Stream.midBase + 6] ∧
    (List.range 7).map (fun k => ir.getSlot k == .empty) = [false, false, false, false, false, false, false] ∧
    (List.range 4).map (fun i => (((drvInp plan).block i).startPc.toNat, (drvInp plan).headers[i]!.startPc.toNat)) =
      [(0, 0), (1, 1), (2, 2), (4, 4)] := by decide +kernel

/-- **The premise of `callReg_mid` holds of a planned program.** -/
theorem targetsOk : TargetsOk ir plan := by
  obtain ⟨n, -, z, hz, l, t, e, b⟩ := shape
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at l t e b
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := l
  obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := t
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := e
  obtain ⟨⟨a0, c0⟩, ⟨a1, c1⟩, ⟨a2, c2⟩, ⟨a3, c3⟩⟩ := b
  have cases7 : ∀ {pc : Nat}, pc < ir.numSlots → pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 := fun h => by
    rw [n] at h; omega
  refine ⟨by rw [z, n], fun pc h hl _ => ?_, fun pc h _ he => ?_, fun pc h hl => ?_⟩
  · rcases cases7 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | (simp_all; done)
  · rcases cases7 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rw [hz]
    rcases cases7 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, t0, by decide, a0, c0⟩
    · exact ⟨1, by decide, t1, by decide, a1, c1⟩
    · exact ⟨2, by decide, t2, by decide, a2, c2⟩
    · rw [l3] at hl; cases hl
    · exact ⟨3, by decide, t4, by decide, a3, c3⟩
    · rw [l5] at hl; cases hl
    · rw [l6] at hl; cases hl

theorem decode3 : decodeAtWithMode ir.version ir.rawText 3 ir.version.staticSyscalls = .ok (.ja 0) := by rfl

theorem plain3 : Plain ir 3 :=
  .inr ⟨by decide +kernel, .ja 0, decode3, .inr (.inl ⟨0, rfl, by decide⟩)⟩

/-- **A run `mid_run` covers**: an indirect call to slot 3 comes out at the block at slot 4. -/
theorem path3 (sys : SyscallHandler) {vm : VmState} (hpc : vm.pc = 3) (hcu : ¬ vm.cu ≤ 0) :
    ∃ st', st'.vm.pc = 4 ∧ MidPath ir sys { vm := vm, coldMidBlock := true } (.cont st') := by
  have hi : Interior ir { vm := vm, coldMidBlock := true } := by
    refine ⟨?_, ?_⟩
    · show vm.pc < _; rw [hpc]; decide
    · show ir.isLeader vm.pc = false; rw [hpc]; decide +kernel
  have hs : stepPackedIr ir sys { vm := vm, coldMidBlock := true } =
      .cont (PackedIrState.clearWins { vm with cu := vm.cu - 1, pc := 4 } (!ir.isLeader 4)) := by
    unfold stepPackedIr
    have h1 : ir.isLeader vm.pc = false := hi.2
    have h2 : (ir.getSlot vm.pc == .empty) = false := by rw [hpc]; decide +kernel
    have h3 : ¬ ir.numSlots ≤ vm.pc := Nat.not_le.mpr hi.1
    have h4 : decodeAtWithMode ir.version ir.rawText vm.pc ir.version.staticSyscalls = .ok (.ja 0) := by rw [hpc]; exact decode3
    simp only [hcu, ge_iff_le, h3, h1, h2, h4, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, IrOpView.ofInsn, stepOpView, hpc]
    rfl
  exact ⟨_, rfl, .step hi (by show Plain ir vm.pc; rw [hpc]; exact plain3) hs (.out fun h => by
    have : ir.isLeader 4 = false := h.2
    exact absurd this (by decide +kernel))⟩

#trjitt_verify_axioms targetsOk
#trjitt_verify_axioms path3

end Trjitt.Backend.X64ColdMidWitness
