import Trjitt.Backend.Arm64IsaAuditSound
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64Live
import Trjitt.Backend.Arm64BranchLinks
import Trjitt.Backend.Arm64RelocNear
import Trjitt.Backend.Arm64HelperWords
import Trjitt.Backend.MachPlanBounds
import Trjitt.Backend.Arm64CallLinks
import Trjitt.Backend.Arm64FrameSlot
import Trjitt.Ir.FrameBounds
import Trjitt.Backend.Arm64DriverCallx
import Trjitt.Backend.Arm64OpSimWide
import Trjitt.Backend.Arm64WideStub
import Trjitt.Backend.Arm64BlockSlices
import Trjitt.Backend.Arm64WinSlot
import Trjitt.Backend.X64ColdSliceWords
import Trjitt.Backend.Arm64MemCallSim
import Trjitt.Backend.Arm64FundedStub

/-!
# One slot of a compiled ARM64 program

`InBlock i u`: the driver state `u` is the one in front of some slot of block `i`, on the way to the block's
last. `At.step`: from a `Live` host in front of that slot, one guest step is matched by the slot's words, up
to the next slot, the block of a taken branch or of a callee, the word behind the caller's block, or the C
caller. `At.syscall` is the slot that asks the host. Every hypothesis of the slot theorems about placement is
discharged by the layout theorems.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64OpSimMacro (macroSlot macroSlot_meta sim_macro condSlot condSlot_meta sim_condMacro wideSlot wideSlot_meta sim_wideMacro)
open Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.PlanFlow
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.Arm64OpSimFrame (frameSlot frameStoreReg_host frameStoreImm_host bumpOf bumpOf_meta slot_frameBump)
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop)

/-! ## Covered programs -/

/-- **The slots this file simulates.** `F` is the size of a stack frame. -/
def SlotOk (F : Nat) (op : IrOpView) : Prop :=
  aluSlot op = true ∨ divSlot op = true ∨ branchSlot op = true ∨ memSlot op = true ∨ op = .exit ∨ op = .empty ∨ (∃ t, op = .callImm t) ∨
    (∃ h, op = .callSyscall h) ∨ frameSlot F op = true ∨ (∃ r, op = .callReg r) ∨ macroSlot op = true ∨ condSlot op = true ∨
    wideSlot op = true ∨ ∃ d, bumpOf op = some d

theorem SlotOk.meta {F : Nat} {op : IrOpView} (h : SlotOk F op) : opSlotStride op = op.slotSpan ∧ op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  rcases h with h | h | h | h | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h | ⟨_, rfl⟩ | h | h | h | ⟨_, h⟩
  · cases op <;> simp only [aluSlot, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, by first | exact Nat.le_refl 1 | exact Nat.le_succ 1⟩
  · cases op <;> simp only [divSlot, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, by first | exact Nat.le_refl 1 | exact Nat.le_succ 1⟩
  · cases op <;> simp only [branchSlot, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, by first | exact Nat.le_refl 1 | exact Nat.le_succ 1⟩
  · cases op <;> simp only [memSlot, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, by first | exact Nat.le_refl 1 | exact Nat.le_succ 1⟩
  all_goals first
    | exact ⟨rfl, rfl, Nat.le_refl 1⟩
    | (cases op <;> simp only [frameSlot, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, Nat.le_refl 1⟩)
    | exact macroSlot_meta h
    | exact condSlot_meta h
    | exact wideSlot_meta h
    | (obtain ⟨a, b, c, d⟩ := bumpOf_meta h; rw [a, b, c, d]; exact ⟨rfl, rfl, Nat.le_refl 1⟩)

/-- Slot `q` compares two keys, each inside one of the two windows `gs`. Slot `q + 3` loads the second word of the first key, slot `q + 1` the first word of the second. -/
def KeyIn (ir : PackedIrProg) (gs : List WindowGuardPlan) (q : Nat) : Prop :=
  ∃ (r2 r3 : UInt8) (a0 a1 : UInt32) (w3 t3 : UInt8) (oa : Int16) (da : UInt16) (w1 t1 : UInt8) (ob : Int16) (db : UInt16) (g0 g1 : WindowGuardPlan),
    ir.getSlot q = .macroOp .pubkeyEqBranch 16 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1 ∧ ir.getSlot (q + 3) = .fastWinLoad w3 .b8 t3 g0.baseReg oa da ∧
    ir.getSlot (q + 1) = .fastWinLoad w1 .b8 t1 g1.baseReg ob db ∧ gs = [g0, g1] ∧
    (g0.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) = oa.toInt - 8 ∧ (a0 &&& 0xFFFF).toNat + 32 ≤ g0.span.toNat) ∧
    (g1.minOff.toInt + (((a0 >>> 16) &&& 0xFFFF).toNat : Int) = ob.toInt ∧ ((a0 >>> 16) &&& 0xFFFF).toNat + 32 ≤ g1.span.toNat)

/-- The slot at `q` of a slice with checks `gs` that ends at `stop`. All but the last leave the windows' base registers alone. -/
structure HeldOk (ir : PackedIrProg) (gs : List WindowGuardPlan) (q stop : Nat) (op : IrOpView) : Prop where
  slot : (heldSlot ir.cfg.stackFrameSize gs op = true ∨ pairHeld ir gs q = true) ∨ KeyIn ir gs q
  base : q + op.slotStride < stop → ∀ g ∈ gs, op.defRegMask &&& IrOpView.regBit g.baseReg = 0

theorem heldSlot_meta {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} (h : heldSlot F gs op = true) :
    (opSlotStride op = op.slotSpan ∧ op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) ∧ op.isBlockTerminator = false := by
  unfold heldSlot at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact ⟨SlotOk.meta (F := F) (.inl h), by cases op <;> simp only [aluSlot, Bool.false_eq_true] at h <;> rfl⟩
  · refine ⟨macroSlot_meta h, ?_⟩
    cases op <;> simp only [macroSlot, Bool.false_eq_true] at h
    · rfl
    · rename_i kind _ _ _ _ _ _ _ _ _; cases kind <;> simp only [Bool.false_eq_true] at h <;> rfl
  · exact ⟨SlotOk.meta (F := F) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))), by cases op <;> simp only [frameSlot, Bool.false_eq_true] at h <;> rfl⟩
  · obtain ⟨g, -, h⟩ := List.any_eq_true.mp h
    cases op <;> simp only [winB, Bool.false_eq_true] at h <;> exact ⟨⟨rfl, rfl, Nat.le_refl 1⟩, rfl⟩
  · exact ⟨SlotOk.meta (F := F) (.inr (.inl h)), by cases op <;> simp only [divSlot, Bool.false_eq_true] at h <;> rfl⟩
  · cases op <;> simp only [loadSlot, Bool.false_eq_true] at h
    exact ⟨⟨rfl, rfl, Nat.le_refl 1⟩, rfl⟩
  · refine ⟨condSlot_meta h, ?_⟩
    cases op <;> simp only [condSlot, Bool.false_eq_true] at h
    rename_i kind _ _ _ _ _ _ _ _ _; cases kind <;> simp only [Bool.false_eq_true] at h <;> rfl

/-- A paired access: two units, two slots, and no end of a block. -/
theorem pairHeld_meta {ir : PackedIrProg} {gs : List WindowGuardPlan} {q : Nat} (h : pairHeld ir gs q = true) :
    opSlotStride (ir.getSlot q) = 2 ∧ (ir.getSlot q).slotStride = 2 ∧ (ir.getSlot q).slotSpan = 2 ∧ (ir.getSlot q).maxCu = 2 ∧ (ir.getSlot q).isBlockTerminator = false := by
  unfold pairHeld at h
  split at h
  · rename_i e; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i e; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem HeldOk.meta {ir : PackedIrProg} {gs : List WindowGuardPlan} {q stop : Nat} (h : HeldOk ir gs q stop (ir.getSlot q)) :
    opSlotStride (ir.getSlot q) = (ir.getSlot q).slotSpan ∧ (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan ∧ 1 ≤ (ir.getSlot q).maxCu := by
  rcases h.slot with (h | h) | h
  · exact (heldSlot_meta h).1
  · obtain ⟨a, b, c, d, -⟩ := pairHeld_meta h
    exact ⟨a.trans c.symm, b.trans c.symm, by omega⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := h
    rw [h]; exact ⟨rfl, rfl, by show 1 ≤ 16; decide⟩

/-- A slot that is no macro is held alone. -/
theorem HeldOk.alone {ir : PackedIrProg} {gs : List WindowGuardPlan} {q stop : Nat} (h : HeldOk ir gs q stop (ir.getSlot q))
    (ha : (match ir.getSlot q with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true) : heldSlot ir.cfg.stackFrameSize gs (ir.getSlot q) = true :=
  (h.slot.resolve_right fun hk => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := hk
    rw [h] at ha; cases ha).resolve_right fun hp => by
    unfold pairHeld at hp
    split at hp
    · rename_i e; rw [e] at ha; cases ha
    · rename_i e; rw [e] at ha; cases ha
    · cases hp

theorem store_not_held {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} (h : memSlot op = true) (hl : loadSlot op = false) : ¬ heldSlot F gs op = true := by
  cases op <;> simp only [memSlot, Bool.false_eq_true] at h <;>
    (try (simp only [loadSlot, reduceCtorEq] at hl; done)) <;> simp [heldSlot, aluSlot, macroSlot, frameSlot, winB, divSlot, loadSlot, condSlot]

theorem wide_not_held {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} (h : wideSlot op = true) : ¬ heldSlot F gs op = true := by
  cases op <;> simp only [wideSlot, Bool.false_eq_true] at h
  rename_i kind _ _ _ _ _ _ _ _ _
  cases kind <;> simp only [Bool.false_eq_true] at h <;> simp [heldSlot, aluSlot, macroSlot, frameSlot, winB, divSlot, loadSlot, condSlot]

theorem bump_not_held {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} {d : Int32} (h : bumpOf op = some d) : ¬ heldSlot F gs op = true := by
  cases op <;> simp only [bumpOf, reduceCtorEq] at h
  · split at h
    · rename_i e
      rw [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨rfl, e⟩ := e
      rename_i a _
      cases a <;> first | (cases e; done) | simp [heldSlot, aluSlot, macroSlot, frameSlot, winB, divSlot, loadSlot, condSlot, Arm64OpSimAlu.trapFree, e]
    · cases h
  · simp [heldSlot, aluSlot, macroSlot, frameSlot, winB, divSlot, loadSlot, condSlot]

/-- **What a slice of block `i` holds**: any covered slots if it has no checks, and else what may stand behind them. -/
structure SliceFit (ir : PackedIrProg) (plan : MachPlan) (i k : Nat) : Prop where
  plain  : checks ir plan i k = [] → ∀ q, Strides ir (startAt ir plan i k) q → q < stopAt ir plan i k → SlotOk ir.cfg.stackFrameSize (ir.getSlot q)
  held   : checks ir plan i k ≠ [] → ∀ q, Strides ir (startAt ir plan i k) q → q < stopAt ir plan i k →
             HeldOk ir (checks ir plan i k) q (stopAt ir plan i k) (ir.getSlot q)
  wf     : ∀ g ∈ checks ir plan i k, g.baseReg.toNat < 11 ∧ 0 < g.span.toNat
  apart  : ∀ g h, checks ir plan i k = [g, h] → winRegOf g.winSlot ≠ winRegOf h.winSlot

/-- Some block starts at `pc`. -/
def IsStart (plan : MachPlan) (pc : Nat) : Prop := ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc

/-- Some slot is an unchecked frame access. -/
def HasFrames (ir : PackedIrProg) : Prop := ∃ pc, pc < ir.numSlots ∧ frameSlot ir.cfg.stackFrameSize (ir.getSlot pc) = true

/-- Unchecked frame accesses occur in versions with fixed frames only. -/
theorem HasFrames.fixed {ir : PackedIrProg} (h : HasFrames ir) (wf : TargetIrWf ir) : ir.version.manualStackFrameBump = false := by
  obtain ⟨pc, hpc, hf⟩ := h
  have h := wf.frames pc hpc
  revert h hf
  cases ir.getSlot pc <;> first | exact fun hf _ => absurd hf Bool.false_ne_true | exact fun _ h => h.1

/-- **The planner's table of indirect targets** has the block of every leader, and the image is small enough for
    the table's tag bit. Both are computable checks. -/
structure TableOk (ir : PackedIrProg) (plan : MachPlan) : Prop where
  leader : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → pc < plan.callxTable.size ∧ ∃ bid, plan.callxTable[pc]! = .directLeader bid ∧
    bid.toNat < plan.blocks.size ∧ plan.blocks[bid.toNat]!.startPc.toNat = pc
  small  : (fin ir plan).1.bytes.size < 2 ^ 31

/-- **A covered program**, compiled for its canonical plan. `reloc` and `fits` are computable checks of the
    compiler's output. That blocks are whole numbers of operations and that control goes to block starts
    follows from `TargetIrWf.heads`. -/
structure Covered (ir : PackedIrProg) (plan : MachPlan) : Prop where
  wf     : TargetIrWf ir
  canon  : LaidPlanWf packedSemantics ir plan
  /-- The program is not entered in the second slot of an `lddw`, where it would trap at once. -/
  start  : (ir.getSlot ir.entryPc == .empty) = false
  fits   : Fits ir plan
  reloc  : relocOk (fin ir plan).1 (fin ir plan).2 = true
  slices : ∀ i, i < plan.blocks.size → ∀ k, k < plan.blocks[i]!.slices.size → SliceFit ir plan i k
  /-- Unchecked frame accesses count on fixed frames. -/
  frames : HasFrames ir → Trjitt.Ir.FrameSafe ir
  /-- An indirect call that can run finds the block of every leader. -/
  table  : CallxLive ir plan → TableOk ir plan
  /-- The prologue branches to a block that starts at the entry. -/
  entry  : ∃ j, j < plan.blocks.size ∧ plan.blocks[j]!.startPc.toNat = ir.entryPc ∧ entryTgt ir plan = j.toUInt32

section
variable {ir : PackedIrProg} {plan : MachPlan}

theorem Covered.planWf (C : Covered ir plan) : MachPlanWf ir plan := C.canon.toMachPlanWf

theorem Covered.plan_eq (C : Covered ir plan) : ∃ cfgS, CallFlagsWf ir { cfgS with rpoOrder := #[] } ∧ plan = buildMachPlan ir cfgS := C.canon.laid_eq

theorem Covered.heads (C : Covered ir plan) : HeadsWf ir := C.wf.heads C.start

/-- A program with a direct call is emitted with depth checks at `exit`. -/
theorem Covered.calls (C : Covered ir plan) {pc : Nat} {t : UInt32} (hpc : pc < ir.numSlots) (h : ir.getSlot pc = .callImm t) : plan.hasInternalCalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := C.plan_eq
  exact F.internalCalls_iff.mpr ⟨pc, hpc, .inl ⟨t, h⟩⟩

theorem Covered.callx (C : Covered ir plan) {pc : Nat} {r : Reg} (hpc : pc < ir.numSlots) (h : ir.getSlot pc = .callReg r) :
    plan.hasCallReg = true ∧ plan.hasInternalCalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := C.plan_eq
  exact ⟨F.callReg_iff.mpr ⟨pc, hpc, r, h⟩, F.internalCalls_iff.mpr ⟨pc, hpc, .inr ⟨r, h⟩⟩⟩

theorem Covered.syscalls (C : Covered ir plan) {pc : Nat} {t : UInt32} (hpc : pc < ir.numSlots) (h : ir.getSlot pc = .callSyscall t) : plan.hasSyscalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := C.plan_eq
  exact F.syscalls_iff.mpr ⟨pc, hpc, t, h⟩

/-- A block runs from one leader to the next. -/
theorem Covered.leads (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) : Bounds ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat := by
  have h := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at h
  generalize plan.blocks[i]! = b at h ⊢
  obtain ⟨cfgS, -, rfl⟩ := C.plan_eq
  exact planned_bounds ir cfgS C.wf.numSlots_lt _ h

theorem Covered.strides (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat :=
  (C.leads hi).strides C.heads C.wf.operands

theorem Covered.bounds (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) :
    plan.blocks[i]!.startPc.toNat < plan.blocks[i]!.endPc.toNat ∧ plan.blocks[i]!.endPc.toNat ≤ ir.numSlots := by
  have h := C.planWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at h
  exact ⟨h.1, h.2.1⟩

/-- The block's debit is the cost of its slots. -/
theorem Covered.cost (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) :
    plan.blocks[i]!.blockMaxCu.toNat = blockCuSum ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat := by
  have hb := C.bounds hi
  have hs := C.wf.slots_lt
  obtain ⟨cfgS, -, rfl⟩ := C.plan_eq
  obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at c1 c2
  rw [c1, c2]
  have := blockCuSum_le_255 ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat
  exact small_id (by omega)

/-! ## The slots of a block -/

/-- The slices follow one another. -/
theorem Covered.shape (C : Covered ir plan) {i k : Nat} (hi : i < plan.blocks.size) (hk : k < plan.blocks[i]!.slices.size) : SliceShape ir plan i k := by
  refine slice_shape ?_ (C.strides hi) (C.cost hi) hk
  obtain ⟨cfgS, -, hp⟩ := C.plan_eq
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  subst hp
  exact buildMachPlan_blockSlices ir cfgS _ hm

theorem Covered.first (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) : 0 < plan.blocks[i]!.slices.size ∧ startAt ir plan i 0 = plan.blocks[i]!.startPc.toNat := by
  refine slice_first ?_
  obtain ⟨cfgS, -, hp⟩ := C.plan_eq
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  subst hp
  exact buildMachPlan_blockSlices ir cfgS _ hm

/-- The last slice of a block hands nothing on. -/
theorem last_keeps {isl : UInt32} {i k : Nat} (hi : i < plan.blocks.size) (hk : k + 1 = plan.blocks[i]!.slices.size) : shares ir plan isl i k = false := by
  by_cases h : shares ir plan isl i k = true
  · obtain ⟨h0, -, -, E⟩ := shares_spec ir plan hi h
    have := E.two
    omega
  · exact Bool.eq_false_iff.mpr h

/-- From `u` over the remaining slots of a slice of block `bi` that ends at `stop`, to `e`. -/
inductive SlotRun (ir : PackedIrProg) (plan : MachPlan) (isl : UInt32) (bi stop : Nat) : SlotSt → SlotSt → Prop
  | done {e : SlotSt} (h : stop ≤ e.pc) : SlotRun ir plan isl bi stop e e
  | step {u e : SlotSt} (h : u.pc < stop) (r : SlotRun ir plan isl bi stop (slotNext ir plan isl bi stop 0 u) e) : SlotRun ir plan isl bi stop u e

theorem slotNext_pc {isl : UInt32} {bi stop : Nat} {u : SlotSt} (h : u.pc < stop) : u.pc < (slotNext ir plan isl bi stop 0 u).pc := by
  unfold slotNext
  rw [ite_eq_left h]
  have := opSlotStride_pos (ir.getSlot u.pc)
  split <;> dsimp only <;> omega

theorem slotRun_loop (isl : UInt32) (bi stop : Nat) : ∀ (n k : Nat) (u : SlotSt), stop ≤ u.pc + n → SlotRun ir plan isl bi stop u (loop (slotNext ir plan isl bi stop) k n u)
  | 0, _, _, h => .done h
  | n + 1, k, u, h => by
    by_cases hu : u.pc < stop
    · refine .step hu (slotRun_loop isl bi stop n (k + 1) _ ?_)
      have := slotNext_pc (ir := ir) (plan := plan) (isl := isl) (bi := bi) hu
      omega
    · have e : ∀ k, slotNext ir plan isl bi stop k u = u := fun k => by unfold slotNext; rw [ite_eq_right hu]
      have : ∀ m k, loop (slotNext ir plan isl bi stop) k m u = u := by
        intro m
        induction m with
        | zero => exact fun _ => rfl
        | succ m ih => intro k; show loop _ _ m (slotNext _ _ _ _ _ k u) = u; rw [e]; exact ih _
      rw [this]
      exact .done (by omega)

theorem SlotRun.keeps {isl : UInt32} {bi stop : Nat} {u e : SlotSt} (h : SlotRun ir plan isl bi stop u e) (X : Nat) : Keeps X (u.buf, u.offs) (e.buf, e.offs) := by
  induction h with
  | done => exact .refl _ _
  | step _ _ ih => exact (keeps_slot ir plan X isl bi _ 0 _).trans ih

/-- At its end the run is over. -/
theorem SlotRun.over {isl : UInt32} {bi stop : Nat} {u e : SlotSt} (h : SlotRun ir plan isl bi stop u e) (hu : stop ≤ u.pc) : u = e := by
  cases h with
  | done _ => rfl
  | step h' _ => omega

/-- An operation in front of a boundary ends at it or in front of it. -/
theorem strides_next {a b : Nat} (h : Strides ir a b) (hlt : a < b) : a + (ir.getSlot a).slotStride ≤ b := by
  cases h with
  | refl => omega
  | step h => exact h.le

theorem SlotRun.mono {isl : UInt32} {bi stop : Nat} {u e : SlotSt} (h : SlotRun ir plan isl bi stop u e) : ∀ x ∈ u.faults.toList, x ∈ e.faults.toList := by
  induction h with
  | done => exact fun _ h => h
  | step _ _ ih => exact fun x hx => ih x ((queues_slot ir plan isl bi _ 0 _).faults x hx)

theorem SlotRun.mono_memCalls {isl : UInt32} {bi stop : Nat} {u e : SlotSt} (h : SlotRun ir plan isl bi stop u e) :
    ∀ x ∈ u.memCalls.toList, x ∈ e.memCalls.toList := by
  induction h with
  | done => exact fun _ h => h
  | step _ _ ih => exact fun x hx => ih x ((queues_slot ir plan isl bi _ 0 _).memCalls x hx)

theorem slots_rest_memCalls {isl : UInt32} {i : Nat} {t : HotSt} {k : Nat} (hk : k < plan.blocks[i]!.slices.size) :
    ∀ x ∈ (sliceOut ir plan isl i t k).memCalls.toList, x ∈ (blockSlots ir plan isl i t).memCalls.toList := by
  obtain ⟨-, b⟩ := slice_rest (ir := ir) (plan := plan) isl i t (k := k + 1) hk 0 (fun h => absurd h (Nat.succ_ne_zero _))
  rw [sliceIn_succ] at b
  exact fun x hx => b.memCalls x (by show x ∈ (sliceEdge ir plan isl i k _).memCalls.toList; rw [edge_memCalls]; exact hx)

/-- **The driver state in front of a slot of slice `si` of block `i`.** -/
structure InBlock (ir : PackedIrProg) (plan : MachPlan) (isl : Arm64Island) (i : Nat) (t : HotSt) (si : Nat) (u : SlotSt) : Prop where
  lt      : i < plan.blocks.size
  block   : BlockAt ir plan isl i t
  pick    : (isl, t) = pickAt ir plan i
  idx     : si < plan.blocks[i]!.slices.size
  shape   : SliceShape ir plan i si
  run     : SlotRun ir plan isl.islandId i (stopAt ir plan i si) u (sliceOut ir plan isl.islandId i t si)
  wf      : CodeBufFixupsWf u.buf
  al      : u.buf.bytes.size % 4 = 0
  strides : Strides ir plan.blocks[i]!.startPc.toNat u.pc
  past    : startAt ir plan i si ≤ u.pc
  /-- What is left of the debit is the cost of the slots left. -/
  cost    : u.cu + blockCuSum ir u.pc plan.blocks[i]!.endPc.toNat = plan.blocks[i]!.blockMaxCu.toNat

/-- The host word of a driver state. -/
abbrev word (u : SlotSt) : Nat := u.buf.bytes.size / 4

/-- The slot's state after it. -/
abbrev after (ir : PackedIrProg) (plan : MachPlan) (isl : Arm64Island) (i si : Nat) (u : SlotSt) : SlotSt := slotNext ir plan isl.islandId i (stopAt ir plan i si) 0 u

/-- The access at `u` shares a word with the next one. -/
abbrev pairAt (ir : PackedIrProg) (plan : MachPlan) (i si : Nat) (u : SlotSt) : Option Pair64 :=
  selectPair64 ir (fixedFrame4K plan.version plan.cfg) u.pc (stopAt ir plan i si) (ir.getSlot u.pc)

/-- The specialized wrapper-call allocation for the slot at `u`. -/
abbrev slotMc (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (u : SlotSt) :
    Option UInt32 × Array UInt32 × Array Arm64MemCall.QueuedMemCall :=
  slotMemCall ir plan i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).2.1 u

/-- Everything the layout says about the slot at `u`. -/
structure Here' (ir : PackedIrProg) (plan : MachPlan) (isl : Arm64Island) (i si : Nat) (u : SlotSt) (tr : TrapTargets) (mc? : Option UInt32) : Prop where
  size : u.buf.bytes.size = 4 * word u
  ext  : CodeBufExtends (emitOpToBuf u.buf (slotEnv ir plan isl.islandId i tr mc?) u.pc (ir.getSlot u.pc)) (fin ir plan).1
  next : word (after ir plan isl i si u) = word u + measureOpWords (slotEnv ir plan isl.islandId i tr mc?) u.pc (ir.getSlot u.pc)
  stubs : ∀ x ∈ (after ir plan isl i si u).faults.toList, FaultAt ir plan isl.islandId x
  memCalls : ∀ x ∈ (after ir plan isl i si u).memCalls.toList, MemCallAt ir plan x

section
variable {isl : Arm64Island} {i si : Nat} {t : HotSt} {u : SlotSt}

/-- Whole operations lead from the start of the slice to the slot. -/
theorem InBlock.strideIn (h : InBlock ir plan isl i t si u) : Strides ir (startAt ir plan i si) u.pc := h.shape.lead.tail h.strides h.past

theorem InBlock.inside (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) : u.pc < plan.blocks[i]!.endPc.toNat := by have := h.shape.le; omega

theorem after_buf (h : u.pc < stopAt ir plan i si) (one : pairAt ir plan i si u = none) :
    (after ir plan isl i si u).buf = emitOpToBuf u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc) ∧
    (after ir plan isl i si u).faults = (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).2.2 ∧
    (after ir plan isl i si u).pc = u.pc + opSlotStride (ir.getSlot u.pc) ∧ (after ir plan isl i si u).cu = u.cu + machOpMaxCu (ir.getSlot u.pc) := by
  unfold after slotNext
  rw [ite_eq_left h, show selectPair64 _ _ _ _ _ = none from one]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem after_memCalls (h : u.pc < stopAt ir plan i si) (one : pairAt ir plan i si u = none) :
    (after ir plan isl i si u).memCalls = (slotMc ir plan i u).2.2 := by
  unfold after slotNext
  rw [ite_eq_left h, show selectPair64 _ _ _ _ _ = none from one]

/-- Two accesses in one word. -/
theorem after_pair (h : u.pc < stopAt ir plan i si) {p : Pair64} (two : pairAt ir plan i si u = some p) :
    (after ir plan isl i si u).buf = u.buf.emitArm64Word p.word ∧ (after ir plan isl i si u).pc = u.pc + 2 ∧ (after ir plan isl i si u).cu = u.cu + machOpMaxCu (ir.getSlot u.pc) + 1 := by
  unfold after slotNext
  rw [ite_eq_left h, show selectPair64 _ _ _ _ _ = some p from two]
  exact ⟨rfl, rfl, rfl⟩

/-- What follows the slots of a slice, up to the end of the block. -/
theorem grew_tail (isl : Arm64Island) (t : HotSt) {k : Nat} (hk : k < plan.blocks[i]!.slices.size) :
    Grew (sliceOut ir plan isl.islandId i t k).buf (blockNext ir plan isl.islandId isl.endBlk i t).buf := by
  refine (slots_rest isl.islandId i t hk).1.trans ?_
  show Grew _ (islandJump _ _ _ _ _)
  unfold islandJump; infer_instance

theorem InBlock.rest (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) :
    SlotRun ir plan isl.islandId i (stopAt ir plan i si) (after ir plan isl i si u) (sliceOut ir plan isl.islandId i t si) := by
  cases h.run with
  | done h' => omega
  | step _ r => exact r

/-- The code behind the slot at `u` is in the image. -/
theorem InBlock.afterExt (F : Fits ir plan) (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) : CodeBufExtends (after ir plan isl i si u).buf (fin ir plan).1 := by
  have g := ((h.rest hlt).keeps 0).buf.trans (grew_tail isl t h.idx)
  exact (g.ext (Nat.lt_of_le_of_lt h.block.ext.bytesPrefix.1 F.code)).trans h.block.ext

theorem InBlock.here (F : Fits ir plan) (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) (one : pairAt ir plan i si u = none) :
    Here' ir plan isl i si u (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1 := by
  have hs : u.buf.bytes.size = 4 * word u := by have := h.al; unfold word; omega
  obtain ⟨e1, e2, e3, e4⟩ := after_buf (isl := isl) hlt one
  refine ⟨hs, ?_, ?_, fun x hx => h.block.faults x ((slots_rest isl.islandId i t h.idx).2.1 x ((h.rest hlt).mono x hx)),
    fun x hx => h.block.memCalls x (slots_rest_memCalls h.idx x ((h.rest hlt).mono_memCalls x hx))⟩
  · rw [← e1]; exact h.afterExt F hlt
  · unfold word
    rw [e1, emitOpToBuf_size, hs]
    unfold word; omega

/-- Behind the slot, whatever it was. -/
theorem InBlock.next' (F : Fits ir plan) (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) {c : Nat}
    (hs : Strides ir u.pc (after ir plan isl i si u).pc) (hc : (after ir plan isl i si u).cu = u.cu + c)
    (hsum : blockCuSum ir u.pc plan.blocks[i]!.endPc.toNat = c + blockCuSum ir (after ir plan isl i si u).pc plan.blocks[i]!.endPc.toNat) : InBlock ir plan isl i t si (after ir plan isl i si u) := by
  have r := h.rest hlt
  have g := (r.keeps 0).buf.trans (grew_tail isl t h.idx)
  have k := (keeps_slot ir plan 0 isl.islandId i (stopAt ir plan i si) 0 u).buf
  refine ⟨h.lt, h.block, h.pick, h.idx, h.shape, r, k.wf (Nat.lt_of_le_of_lt (Nat.le_trans g.le h.block.ext.bytesPrefix.1) F.code) h.wf, k.al h.al, h.strides.trans hs, Nat.le_trans h.past hs.le, ?_⟩
  have := h.cost
  rw [hc]; omega

theorem InBlock.next (F : Fits ir plan) (h : InBlock ir plan isl i t si u) (hlt : u.pc < stopAt ir plan i si) (one : pairAt ir plan i si u = none)
    (hm : opSlotStride (ir.getSlot u.pc) = (ir.getSlot u.pc).slotSpan ∧ (ir.getSlot u.pc).slotStride = (ir.getSlot u.pc).slotSpan ∧ 1 ≤ (ir.getSlot u.pc).maxCu) :
    InBlock ir plan isl i t si (after ir plan isl i si u) := by
  obtain ⟨e1, e2, e3, e4⟩ := after_buf (isl := isl) hlt one
  obtain ⟨m1, m2, m3⟩ := hm
  refine h.next' F hlt (c := (ir.getSlot u.pc).maxCu) ?_ e4 ?_
  · rw [e3, m1, ← m2]; exact .step (.refl _)
  · rw [e3, m1, ← m2]; exact blockCuSum_of_lt ir (h.inside hlt)

end

end

/-! ## A slot -/

export Trjitt.Backend.X64BlockRun (Took)

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64}

/-- The facts of one run: a covered program, a host that serves store faults, and the image and the frame in place. -/
structure Setting (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base fb : BitVec 64) : Prop where
  cov    : Covered ir plan
  serves : ServesFaults H
  img    : ImageAt env base (image ir plan)
  wf     : EnvWf env
  room   : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len
  /-- The native stack holds the deepest call chain. -/
  deep   : plan.hasInternalCalls = true → env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat
  /-- The image is not at address 0, which the resolver returns for "no target". -/
  place  : plan.hasCallReg = true → base ≠ 0#64 ∧ base.toNat + 2 ^ 32 ≤ 2 ^ 64
  sysWf  : TargetSyscallWf sys

/-- **Where a `callx` into the middle of a block leaves the host**: at the entry of the cold stepper, with the
    target's slot and its run in the window registers. -/
structure Landed (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  rel    : Boundary s st 0
  code   : CodeBuf.LoadedArm64 s base (image ir plan)
  lands  : Landing base (fidWord ir plan 27) (tableWord ir plan st.vm.pc).toBitVec st.vm.pc s
  inv    : ∃ arena o, MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s ∧ FramesOk ir plan o st.vm.frames
  caller : Caller env.ctx sp ra fb s.mem
  size   : 11 ≤ st.vm.regs.size
  inside : st.vm.pc < ir.numSlots
  middle : ir.isLeader st.vm.pc = false ∧ st.coldMidBlock = true

/-- **Where an `exit` leaves the host when the stepper made the call**: behind the `blr` of the shared call sequence, whose two loads
    fetch the caller's link and the slot to go on from. `kept` says what the invariant is once they have run. -/
structure Resumed (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  rel    : Boundary s st 0
  code   : CodeBuf.LoadedArm64 s base (image ir plan)
  at'    : r .PC s = stepAt ir plan base
  align  : CheckSPAlignment s
  slot   : read_mem_bytes 8 (r (.GPR 31#5) s + 24#64) s = BitVec.ofNat 64 st.vm.pc
  kept   : ∃ arena o, FramesOk ir plan o st.vm.frames ∧ ∀ u : ArmState, u.mem = s.mem → r (.GPR 31#5) u = r (.GPR 31#5) s + 32#64 →
    r (.GPR 30#5) u = read_mem_bytes 8 (r (.GPR 31#5) s + 16#64) s → (∀ rn ∈ ([0#5, 29#5, xCallDepth, xFrameTop] : List (BitVec 5)), r (.GPR rn) u = r (.GPR rn) s) →
    MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st u
  caller : Caller env.ctx sp ra fb s.mem
  size   : 11 ≤ st.vm.regs.size
  warm   : st.coldMidBlock = false
  callx  : CallxLive ir plan
  place  : st.vm.pc ≤ ir.numSlots ∧ (st.vm.pc < ir.numSlots → ir.isLeader st.vm.pc = true)

/-- **A slot of a checked slice writes no register outside its mask.** -/
theorem held_spares {F : Nat} {gs : List WindowGuardPlan} {c : Nat} {st st' : PackedIrState} (hs : heldSlot F gs (ir.getSlot st.vm.pc) = true)
    (hw : (ir.getSlot st.vm.pc).operandOk ir.version ir.numSlots st.vm.pc = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (took : Took ir sys c st st') {r : Reg} (hr : (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit r = 0) : st'.vm.getReg r = st.vm.getReg r := by
  have h : stepOpView ir sys (ir.getSlot st.vm.pc) st false = .cont st' ∨ ∃ d sh, stepOpView ir sys (ir.getSlot st.vm.pc) st false = .contSpan d st' sh := by
    have eq : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← hcold]
    have e := stepPackedIr_hot (sys := sys) hcu hpc hcold rfl
    rw [eq] at e
    rw [← e]
    exact took.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩
  generalize ir.getSlot st.vm.pc = op at *
  unfold heldSlot at hs
  simp only [Bool.or_eq_true] at hs
  have key : ∀ {d : Reg} {v : UInt64} (vm : VmState), d.toNat < 10 → IrOpView.regBit d &&& IrOpView.regBit r = 0 → (vm.setReg d v).getReg r = vm.getReg r := fun vm hd h =>
    vmState_getReg_setReg_ne vm _ _ _ (Ne.symm (X64BlockRun.regBit_ne (by omega) h))
  rcases hs with (((((hs | hs) | hs) | hs) | hs) | hs) | hs
  · exact computed_spares (.inl hs) hw h hr
  · exact computed_spares (.inr hs) hw h hr
  · cases op <;> simp only [frameSlot, Bool.false_eq_true] at hs <;> simp only [IrOpView.defRegMask] at hr <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;>
      (repeat' split at h) <;> first
        | (cases h; done)
        | (cases h; rfl)
        | (cases h; exact key _ (by simpa only [IrOpView.operandOk, wregOk, decide_eq_true_eq] using hw) hr)
  · obtain ⟨g, -, hs⟩ := List.any_eq_true.mp hs
    cases op <;> simp only [winB, Bool.false_eq_true] at hs <;> simp only [IrOpView.defRegMask] at hr <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;>
      (repeat' split at h) <;> first
        | (cases h; done)
        | (cases h; rfl)
        | (cases h; exact key _ (by simp only [IrOpView.operandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hw; omega) hr)
  · have dst : ∀ {d : Reg} {a : AluOp} {c : Bool}, (!Arm64OpSimAlu.trapFree a) = true → (wregOk d || (d == 10 && a == .add && c)) = true → d.toNat < 10 := fun {d a c} h1 h2 => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, wregOk, decide_eq_true_eq] at h2
      rcases h2 with h2 | ⟨⟨-, e⟩, -⟩
      · exact h2
      · cases a <;> first | (cases e; done) | (cases h1; done)
    cases op <;> simp only [divSlot, Bool.false_eq_true] at hs <;> simp only [IrOpView.defRegMask] at hr <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;>
      (repeat' split at h) <;> first
        | (cases h; done)
        | (cases h; exact key _ (by simp only [IrOpView.operandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hw; omega) hr)
        | (cases h; exact key _ (dst hs hw) hr)
  · cases op <;> simp only [loadSlot, Bool.false_eq_true] at hs <;> simp only [IrOpView.defRegMask] at hr <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;>
      (repeat' split at h) <;> first
        | (cases h; done)
        | (cases h; exact key _ (by simp only [IrOpView.operandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hw; omega) hr)
  · exact cond_spares hs hw h hr

/-- Where a slot leaves the guest and the host. -/
inductive StepRes (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64)
    (st : PackedIrState) (g : HostSide) (s : ArmState) (n next j : Nat) : Prop
  /-- On to the slot behind it. The slot may cost less than the block was debited for it. -/
  | on {c k : Nat} {st' : PackedIrState} {t : ArmState} (hc : c ≤ (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (pc : st'.vm.pc = next) (cu : st'.vm.cu.toInt = st.vm.cu.toInt - c)
      (live : Live ir plan env base sp ra fb st' (n - (ir.getSlot st.vm.pc).maxCu) j t)
      -- The windows of a checked slice stay held, but for those whose base the slot writes.
      (win : ∀ gs, heldSlot ir.cfg.stackFrameSize gs (ir.getSlot st.vm.pc) = true → Held ir.version env gs st s → (∀ g ∈ gs, (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
        Held ir.version env gs st' t)
  /-- To the block of a taken branch or of a callee. -/
  | jump {c k : Nat} {st' : PackedIrState} {t : ArmState} (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (ends : (ir.getSlot st.vm.pc).isBlockTerminator = true)
      (lands : st'.vm.pc ∈ Reach.starts ir st.vm.pc (ir.getSlot st.vm.pc)) (inside : st'.vm.pc < ir.numSlots)
      (live : Live ir plan env base sp ra fb st' (n - c) (wordOf (fin ir plan).2 (pcToBlk ir plan st'.vm.pc)) t)
  /-- Behind the block of the call that a nested `exit` returns to. -/
  | back {c k i : Nat} {st' : PackedIrState} {t : ArmState} (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (ends : (ir.getSlot st.vm.pc).isBlockTerminator = true) (site : RetSite ir plan st'.vm.pc i) (live : Live ir plan env base sp ra fb st' (n - c) (behind ir plan i) t)
  /-- A specialized memory-wrapper `.callImm` answered inline, returning behind its call site. -/
  | answered {c n' k i : Nat} {st1 stF : PackedIrState} {t : ArmState}
      (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st1) (path : GPath ir sys n' st1 stF)
      (run : StepN (oracleMachine H) k (s, g) (t, g))
      (side : HostSide.of stF.vm = HostSide.of st.vm) (lay : ExtMemLayoutEq st.vm.mem stF.vm.mem)
      (ends : (ir.getSlot st.vm.pc).isBlockTerminator = true) (site : RetSite ir plan stF.vm.pc i)
      (live : Live ir plan env base sp ra fb stF (n - c) (behind ir plan i) t)
  /-- Into the stepper, which made the call a nested `exit` returns from. -/
  | resume {c k : Nat} {st' : PackedIrState} {t : ArmState} (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (h : Resumed ir plan env base sp ra fb st' t)
  /-- To the block an indirect call leads to. -/
  | enter {c k i : Nat} {st' : PackedIrState} {t : ArmState} (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (ends : (ir.getSlot st.vm.pc).isBlockTerminator = true)
      (lt : i < plan.blocks.size) (pc : st'.vm.pc = plan.blocks[i]!.startPc.toNat) (live : Live ir plan env base sp ra fb st' (n - c) (wordOf (fin ir plan).2 i.toUInt32) t)
  /-- Into the middle of a block. -/
  | middle {c k : Nat} {st' : PackedIrState} {t : ArmState} (hc : c = (ir.getSlot st.vm.pc).maxCu) (took : Took ir sys c st st')
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) (callx : CallxLive ir plan) (h : Landed ir plan env base sp ra fb st' t)
  /-- The guest halted, and the host is back in the C caller. -/
  | halt {code : ExitCode} {vm : VmState} {k : Nat} {t : ArmState} (hs : stepPackedIr ir sys st = .halt code vm)
      (run : StepN (oracleMachine H) k (s, g) (t, g)) (ho : Observed env.ctx sp ra code vm t)

theorem lay_of_eq {m m' : GuestMem} (h : m' = m) : ExtMemLayoutEq m m' := h ▸ extMemLayoutEq_refl _

theorem slot_cu {cu cu' : Int64} {c : Nat} (h : cu' = cu - Int64.ofInt (c : Int)) (h1 : (c : Int) ≤ cu.toInt) :
    cu'.toInt = cu.toInt - c := by
  rw [h]; exact int64_sub_nat_toInt_exact cu c h1

variable {H : HostCallContract ir.version env sys}

theorem Setting.epilogue (X : Setting ir plan H base fb) : ∃ b, Epilogue b (fin ir plan).1 (fidWord ir plan 14) := by
  obtain ⟨b, w, z, x⟩ := X.cov.fits.epilogue.2.2.word X.cov.fits
  exact ⟨b, w, z, x⟩

/-- The exit codes of the traps a compiled slot can take. -/
def trapCode : ExitCode → Bool
  | .accessViolation | .divByZeroOrOverflow | .callDepthExceeded | .invalidCallTarget => true
  | _ => false

/-- **A stopped host returns**, given that the driver queued the fault with that halt pc, refund and code. -/
theorem Setting.halts (X : Setting ir plan H base fb) {vm : VmState} {n q : Nat} {t : ArmState} {isl : UInt32} {x : QueuedFaultStub}
    (h : Stopped ir plan env base sp ra fb vm n q t) (hx : FaultAt ir plan isl x) (hq : q = wordOf (fin ir plan).2 x.targetId) (hpc : x.haltPc = vm.pc) (hr : x.cuRefund = n)
    (hcode : trapCode x.exitCode = true) (hn : n < 2 ^ 32) (hp : vm.pc < 2 ^ 32) :
    ∃ k u, StepN arm64HostMachine k t u ∧ haltRel env.ctx sp ra x.exitCode vm u := by
  obtain ⟨b, E⟩ := X.epilogue
  by_cases hs : n < 65536
  · have S := X.cov.fits.fault_here X.cov.reloc X.img X.wf hx (by omega)
    rw [← hq, hpc, hr] at S
    exact h.halts X.wf (fun e => by rw [e] at hcode; cases hcode) hs hp E S
  · refine h.wide X.cov.fits X.cov.reloc E hx hq hpc hr (by omega) (by omega) ?_
    revert hcode
    cases x.exitCode <;> simp [trapCode]

/-- The slot at `u`, with a live host in front of it. -/
structure At (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (isl : Arm64Island) (i : Nat) (t : HotSt) (si : Nat) (u : SlotSt)
    (st : PackedIrState) (s : ArmState) (n : Nat)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  blk  : InBlock ir plan isl i t si u
  inS  : u.pc < stopAt ir plan i si
  one  : pairAt ir plan i si u = none
  live : Live ir plan env base sp ra fb st (n + (ir.getSlot u.pc).maxCu) (word u) s
  pc   : st.vm.pc = u.pc
  fund : ((n + (ir.getSlot u.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt
  /-- `n` is what the slots behind it cost. -/
  rest : n + ((ir.getSlot u.pc).maxCu + u.cu) = plan.blocks[i]!.blockMaxCu.toNat

section Slot
variable {isl : Arm64Island} {i si n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState}

theorem At.lt (A : At ir plan env base sp ra fb isl i t si u st s n) : u.pc < plan.blocks[i]!.endPc.toNat := A.blk.inside A.inS

theorem At.num (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) : st.vm.pc < ir.numSlots := by
  have := X.cov.bounds A.blk.lt
  have := A.lt
  rw [A.pc]; omega

theorem At.funded (A : At ir plan env base sp ra fb isl i t si u st s n) (h : 1 ≤ (ir.getSlot u.pc).maxCu) : ¬ st.vm.cu ≤ 0 := by
  rw [Int64.le_iff_toInt_le]
  show ¬ st.vm.cu.toInt ≤ 0
  have := A.fund
  omega

theorem At.refund (A : At ir plan env base sp ra fb isl i t si u st s n) (h : trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu) :
    (if plan.blocks[i]!.blockMaxCu.toNat ≥ trapUsed (ir.getSlot u.pc) u.cu then plan.blocks[i]!.blockMaxCu.toNat - trapUsed (ir.getSlot u.pc) u.cu else 0) = n := by
  have := A.rest
  rw [h, ite_eq_left (by omega)]
  omega

theorem vers (X : Setting ir plan H base fb) : plan.version = ir.version ∧ plan.cfg = ir.cfg := ⟨X.cov.planWf.version_eq, X.cov.planWf.cfg_eq⟩

theorem At.spares (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {F c : Nat} {gs : List WindowGuardPlan} {st' : PackedIrState}
    (hs : heldSlot F gs (ir.getSlot st.vm.pc) = true) (took : Took ir sys c st st') {r : Reg} (hr : (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit r = 0) : st'.vm.getReg r = st.vm.getReg r := by
  have hm := (heldSlot_meta hs).1
  exact held_spares hs (X.cov.wf.operands _ (A.num X)) (A.funded (by rw [← A.pc]; exact hm.2.2)) (A.num X) A.live.cold took hr

/-- Every slot that only computes, once its slot theorem has been applied. -/
theorem At.computed (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (H' : Here' ir plan isl i si u (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1)
    {g : HostSide} (hc : (ir.getSlot u.pc).maxCu = 1) {q : Nat}
    (hq : q = word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc))
    (h : SlotStep Quiet base (image ir plan) ir sys st s n (u.pc + (ir.getSlot u.pc).slotSpan) q) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  obtain ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have e1 : (ir.getSlot st.vm.pc).maxCu = 1 := by rw [A.pc]; exact hc
  have hf1 := A.fund
  rw [hc] at hf1
  have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next, ← hq]; exact h8
  have L := A.live.quiet h9 h7 h8' h4 h5
  refine .on (c := 1) (Nat.le_of_eq e1.symm) (.inl ⟨h1, rfl⟩) (stepN_oracle H g h6) (lay_of_eq h9.2.1) h2 (by rw [h3]; exact cu_pred_toInt (by omega)) ?_
    fun gs hs hW hb => hW.quiet X.wf h9 fun g hg => A.spares X hs (.inl ⟨h1, rfl⟩) (hb g hg)
  rw [e1, hc]; exact L

/-- **Arithmetic.** -/
theorem At.alu (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : aluSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 := by
    revert hop; cases ir.getSlot u.pc <;> simp only [aluSlot, Bool.false_eq_true, false_implies] <;> exact fun _ => rfl
  have rel := A.live.rel
  rw [hc] at rel
  have h := slotSim_alu base u.buf (fin ir plan).1 (fin ir plan).2 (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1)
    (word u) n ir sys st s (by rw [A.pc]; exact ⟨X.cov.wf.operands, (vers X).1, hop⟩) A.live.size (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size
    (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  exact A.computed X H' hc rfl h

/-- **An arithmetic macro**, which charges its whole price at once. -/
theorem At.macro (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : macroSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have rel := A.live.rel
  have fund := A.fund
  have h := sim_macro (sys := sys) (env := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) (n := n) base (b := u.buf)
    (offs := (fin ir plan).2) X.cov.wf.operands (by rw [A.pc]; exact hop) A.live.size (A.num X) A.live.cold (by rw [A.pc]; omega) (by rw [A.pc]; exact rel)
    A.blk.wf H'.size (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  obtain ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next]; exact h8
  refine .on (by rw [A.pc]; exact Nat.le_refl _) h1 (stepN_oracle H g h6) (lay_of_eq h9.2.1) h2 (slot_cu h3 (by omega)) ?_
    fun gs hs hW hb => hW.quiet X.wf h9 fun g hg => A.spares X hs h1 (hb g hg)
  rw [A.pc, Nat.add_sub_cancel]
  exact A.live.quiet h9 h7 h8' h4 h5

/-- **A selecting macro**, whose words give back what its outcome did not cost. -/
theorem At.condMacro (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : condSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have rel := A.live.rel
  have fund := A.fund
  have h := sim_condMacro (sys := sys) (env := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) (n := n) base (b := u.buf)
    (offs := (fin ir plan).2) X.cov.wf.operands (by rw [A.pc]; exact hop) A.live.size (A.num X) A.live.cold (by rw [A.pc]; omega) (by rw [A.pc]; exact rel)
    A.blk.wf H'.size (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  obtain ⟨c, hc, st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next]; exact h8
  refine .on (by rw [A.pc]; exact hc) h1 (stepN_oracle H g h6) (lay_of_eq h9.2.1) h2 (slot_cu h3 (by omega)) ?_
    fun gs hs hW hb => hW.quiet X.wf h9 fun g hg => A.spares X hs h1 (hb g hg)
  rw [A.pc, Nat.add_sub_cancel]
  exact A.live.quiet h9 h7 h8' h4 h5

/-- **A 128-bit macro.** -/
theorem At.wideMacro (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : wideSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have rel := A.live.rel
  have fund := A.fund
  have h := sim_wideMacro (sys := sys) (env := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) (n := n) base (b := u.buf)
    (offs := (fin ir plan).2) X.cov.wf.operands (by rw [A.pc]; exact hop) A.live.size (A.num X) A.live.cold (by rw [A.pc]; omega) (by rw [A.pc]; exact rel)
    A.blk.wf H'.size (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  obtain ⟨c, hc, st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next]; exact h8
  refine .on (by rw [A.pc]; exact hc) h1 (stepN_oracle H g h6) (lay_of_eq h9.2.1) h2 (slot_cu h3 (by omega)) ?_
    fun gs hs _ _ => absurd hs (by rw [A.pc]; exact wide_not_held hop)
  rw [A.pc, Nat.add_sub_cancel]
  exact A.live.quiet h9 h7 h8' h4 h5

/-- **A manual frame bump** moves `r10` and the pinned register. -/
theorem At.bump (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {d : Int32} (hop : bumpOf (ir.getSlot u.pc) = some d) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  obtain ⟨hc, hs, -⟩ := bumpOf_meta hop
  have rel := A.live.rel
  rw [hc] at rel
  have hf1 := A.fund
  rw [hc] at hf1
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  obtain ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := slot_frameBump (sys := sys) (env := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) (n := n)
    (b := u.buf) (cb := (fin ir plan).1) (offs := (fin ir plan).2) (base := base) (op := ir.getSlot u.pc) hop (by rw [A.pc]) A.live.size (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size (by rw [A.pc]; exact H'.ext)
    A.live.at' I.inv
  obtain ⟨hf, hm, hfr, hI⟩ := h9
  have hmem : t'.mem = s.mem := hf.mem_eq_of_pure
  obtain ⟨L, hp, hg⟩ := I.mapped
  have e1 : (ir.getSlot st.vm.pc).maxCu = 1 := by rw [A.pc]; exact hc
  refine .on (c := 1) (Nat.le_of_eq e1.symm) (.inl ⟨h1, rfl⟩) (stepN_oracle H g h6) (lay_of_eq hm) (by rw [h2, A.pc, hs]) (by rw [h3]; exact cu_pred_toInt (by omega)) ?_
    fun gs hs _ _ => absurd hs (by rw [A.pc]; exact bump_not_held hop)
  rw [e1, hc, Nat.add_sub_cancel]
  rw [A.pc] at h8
  exact ⟨h7, by rw [H'.next]; exact h8, ⟨arena, o, ⟨hI, I.site, by rw [hfr]; exact I.room, L, hp, by rw [hm]; exact hg.congr I.site.wf hmem⟩, by rw [hfr]; exact F⟩,
    by rw [hmem]; exact A.live.caller, Nat.le_trans A.live.size (Nat.le_of_eq h4.symm), h5⟩

/-! ### Stubs -/

deriving instance DecidableEq for TrapSite

/-- The target a fault site of the slot is given. -/
def siteOf (t : TrapTargets) : TrapSite → UInt32
  | .divZero => t.divZero | .divOvf => t.divOvf | .avLoad => t.avLoad | .avStore => t.avStore
  | .callDepth => t.callDepth | .invalidCall => t.invalidCall | .sysAbort => t.sysAbort

theorem siteOf_set (t : TrapTargets) (a b : TrapSite) (id : UInt32) : siteOf (t.set a id) b = if a = b then id else siteOf t b := by
  cases a <;> cases b <;> rfl

/-- **The stub of a slot's only fault.** -/
theorem At.stub1 (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {site : TrapSite} {code : ExitCode} {kind len : UInt32}
    (hl : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(site, code, kind, len)])
    (hu : trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu) :
    FaultAt ir plan isl.islandId ⟨siteOf (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 site, u.pc, n, code, kind, len⟩ := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  refine H'.stubs _ ?_
  rw [(after_buf (isl := isl) A.inS A.one).2.1]
  unfold slotTraps
  rw [hl, A.refund hu]
  simp only [allocFaults, siteOf_set, ↓reduceIte, Array.toList_push]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- The stubs of a slot with two faults. -/
theorem At.stub2 (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {a b : TrapSite} {code code' : ExitCode} {k l k' l' : UInt32}
    (hl : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(a, code, k, l), (b, code', k', l')]) (hab : b ≠ a)
    (hu : trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu) :
    FaultAt ir plan isl.islandId ⟨siteOf (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 a, u.pc, n, code, k, l⟩ ∧
    FaultAt ir plan isl.islandId ⟨siteOf (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 b, u.pc, n, code', k', l'⟩ := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have e := (after_buf (isl := isl) A.inS A.one).2.1
  constructor
  all_goals
    refine H'.stubs _ ?_
    rw [e]
    unfold slotTraps
    rw [hl, A.refund hu]
    simp only [allocFaults, siteOf_set, ↓reduceIte, Array.toList_push, hab, List.append_assoc, List.cons_append, List.nil_append]
    simp

theorem At.halted (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {g : HostSide} {vm : VmState} {tr : UInt32} {code : ExitCode}
    {kind len : UInt32} {k : Nat} {t' : ArmState} (hs : stepPackedIr ir sys st = .halt code vm) (run : StepN (oracleMachine H) k (s, g) (t', g))
    (hx : FaultAt ir plan isl.islandId ⟨tr, u.pc, n, code, kind, len⟩) (h : Stopped ir plan env base sp ra fb vm n (wordOf (fin ir plan).2 tr) t')
    (hpc : vm.pc = u.pc) (hcode : trapCode code = true) {N next j : Nat} : StepRes ir plan H base sp ra fb st g s N next j := by
  have h1 := X.cov.bounds A.blk.lt
  have h2 := plan.blocks[i]!.blockMaxCu.toNat_lt
  have h3 := A.rest
  have h4 := X.cov.wf.numSlots_lt
  have h5 := A.lt
  obtain ⟨k', w, r', hh⟩ := X.halts h hx rfl hpc.symm rfl hcode (by omega) (by omega)
  exact .halt hs (run.trans (stepN_oracle H g r')) (.of_haltRel hh)

/-! ### Branches -/

/-- A taken branch goes to a place the planner starts a block at. -/
theorem branch_lands {op : IrOpView} {pc : Nat} (hop : branchSlot op = true) (hw : op.operandOk ir.version ir.numSlots pc = true) :
    op.isBlockTerminator = true ∧ takenPc pc op ∈ Reach.starts ir pc op ∧ takenPc pc op < ir.numSlots := by
  revert hop hw
  cases op with
  | ja off => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw⟩
  | jcc64Imm _ _ off _ => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
  | jcc64Reg _ _ _ off => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
  | jcc32Imm _ _ off _ => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
  | jcc32Reg _ _ _ off => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
  | fusedCmpBranch => intro _ hw; exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.1.2⟩
  | _ => intro h; exact absurd h (by simp [branchSlot])

/-- **A direct branch.** -/
theorem At.branch (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : branchSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hz := H'.size
  have ext := H'.ext
  have hnext := H'.next
  have R := X.cov.reloc
  rw [← A.pc] at ext hnext hop ⊢
  have lands := branch_lands hop (X.cov.wf.operands _ (A.num X))
  have rel := A.live.rel
  have fund := A.fund
  rw [← A.pc] at rel fund
  by_cases hj : ∃ off, ir.getSlot st.vm.pc = .ja off
  · obtain ⟨off, hj⟩ := hj
    rw [hj] at ext rel fund
    have fund : ((n + 1 : Nat) : Int) ≤ st.vm.cu.toInt := fund
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have site := relocOk_site (b' := u.buf) (op := encodeB 0#26) (kind := fixupB26) R ext rfl hz hz
    obtain ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sim_ja (sys := sys) base hcu (A.num X) A.live.cold hj rel site ext A.live.at'
    refine .jump (c := 1) (by rw [hj]; rfl) (.inl ⟨h1, rfl⟩) (stepN_oracle H g h6) (lay_of_eq h9.2.1) lands.1 (by rw [show st'.vm.pc = takenPc st.vm.pc (ir.getSlot st.vm.pc) by rw [h2, hj]; rfl]; exact lands.2.1)
      (by rw [show st'.vm.pc = takenPc st.vm.pc (ir.getSlot st.vm.pc) by rw [h2, hj]; rfl]; exact lands.2.2) ?_
    rw [hj]
    refine A.live.quiet h9 h7 ?_ h4 h5
    rw [h2]; exact h8
  · have L := branch_link (env := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) R hop hz ext
    obtain ⟨taken, st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sim_branch (sys := sys) base X.cov.wf.operands (vers X).1 hop A.live.size
      (by have := A.fund; rw [← A.pc] at this; omega) (A.num X) A.live.cold rel A.blk.wf hz L ext A.live.at'
    have hcu := slot_cu h3 (by omega)
    cases taken with
    | false =>
      refine .on (Nat.le_refl _) h1 (stepN_oracle H g h6) (lay_of_eq h9.2.1) h2 hcu ?_
        fun gs hs hW hb => hW.quiet X.wf h9 fun g hg => A.spares X hs h1 (hb g hg)
      rw [Nat.add_sub_cancel, hnext]
      exact A.live.quiet h9 h7 h8 h4 h5
    | true =>
      refine .jump rfl h1 (stepN_oracle H g h6) (lay_of_eq h9.2.1) lands.1 (by rw [h2]; exact lands.2.1) (by rw [h2]; exact lands.2.2) ?_
      rw [Nat.add_sub_cancel]
      refine A.live.quiet h9 h7 ?_ h4 h5
      rw [h2]; exact h8

/-! ### Division -/

/-- An unsigned division. -/
def unsignedDiv : IrOpView → Bool
  | .alu64Imm aop _ _ | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _ => aop == .div || aop == .mod
  | _ => false

theorem udiv_cases {aop : AluOp} : (aop == .div || aop == .mod) = true → aop = .div ∨ aop = .mod := by
  cases aop <;> first | exact fun h => absurd h (by decide) | exact fun _ => .inl rfl | exact fun _ => .inr rfl

/-- An unsigned division never overflows. -/
theorem unsigned_div {vm : VmState} (h : unsignedDiv (ir.getSlot st.vm.pc) = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) :
    stepPackedIr ir sys st ≠ .halt .divByZeroOrOverflow { vm with faultKind := FAULT_DIV_OVERFLOW } := by
  rw [stepPackedIr_hot hcu hpc hcold rfl]
  generalize ir.getSlot st.vm.pc = op at h ⊢
  cases op <;> simp only [unsignedDiv, Bool.false_eq_true] at h <;> rename_i aop _ _ <;>
    (have ha := udiv_cases h) <;>
    rcases ha with rfl | rfl <;> simp only [stepOpView] <;> split <;> intro e <;> injection e <;> rename_i e <;>
    exact absurd (congrArg VmState.faultKind e) (show FAULT_DIV_BY_ZERO ≠ FAULT_DIV_OVERFLOW by decide)

/-- Exact trap list at any division, including an empty list for a safe constant. -/
theorem div_faults {op : IrOpView} (h : divSlot op = true) :
    slotFaults (baseEnv ir plan).isInvalidCallImm false op =
    match op with
    | .alu64Imm _ _ imm | .alu32Imm _ _ imm =>
      if imm == 0 then [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0)]
      else if signedSlot op && imm == -1 then [(.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)]
      else []
    | _ =>
      if unsignedDiv op then [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0)]
      else [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0), (.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)] := by
  cases op <;> simp only [divSlot, Bool.false_eq_true] at h <;> rename_i aop _ _ <;> cases aop <;>
    first | exact absurd h (by decide) | rfl

#trjitt_verify_axioms div_faults

/-- A constant divisor is zero in the emitter's sense exactly if the constant is. -/
theorem imm_zero {ver : Version} {sg : Bool} {imm : Int32} (h : (immDivisor ver sg imm == 0) = true) : imm = 0 := by
  have low : (immDivisor ver sg imm).toUInt32 = imm.toUInt32 := by
    unfold immDivisor
    split
    · exact low32_sext imm
    split
    · exact UInt32.toUInt32_toUInt64 _
    · exact low32_sext imm
  rw [eq_of_beq h] at low
  exact Int32.toBitVec_inj.mp (congrArg UInt32.toBitVec low.symm)

/-- A slot with a branch to the zero-divisor stub has that stub. -/
theorem zero_faults {op : IrOpView} (hd : divSlot op = true) (h : zeroSite ir.version op = true) :
    slotFaults (baseEnv ir plan).isInvalidCallImm false op = [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0)] ∨
    slotFaults (baseEnv ir plan).isInvalidCallImm false op =
      [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0), (.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)] := by
  cases op <;> simp only [divSlot, Bool.false_eq_true] at hd
  case alu64Imm aop _ imm =>
    obtain rfl := imm_zero h
    cases aop <;> first | exact absurd hd (by decide) | exact .inl rfl
  case alu32Imm aop _ imm =>
    obtain rfl : imm = 0 := Int32.toBitVec_inj.mp (congrArg UInt32.toBitVec (eq_of_beq h))
    cases aop <;> first | exact absurd hd (by decide) | exact .inl rfl
  all_goals rename_i aop _ _; cases aop <;> first | exact absurd hd (by decide) | exact .inl rfl | exact .inr rfl

/-- A slot with a branch to the overflow stub has that stub. -/
theorem ovf_faults {op : IrOpView} (hd : divSlot op = true) (h : ovfSite ir.version op = true) :
    slotFaults (baseEnv ir plan).isInvalidCallImm false op = [(.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)] ∨
    slotFaults (baseEnv ir plan).isInvalidCallImm false op =
      [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0), (.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)] := by
  cases op <;> simp only [divSlot, Bool.false_eq_true] at hd <;> simp only [ovfSite, signedSlot, Bool.and_eq_true] at h
  case alu64Imm aop _ imm =>
    obtain rfl : imm = -1 := eq_of_beq h.2.1
    cases aop <;> first | exact absurd hd (by decide) | exact absurd h.1 (by decide) | exact .inl rfl
  case alu32Imm aop _ imm =>
    obtain rfl : imm = -1 := eq_of_beq h.2.1
    cases aop <;> first | exact absurd hd (by decide) | exact absurd h.1 (by decide) | exact .inl rfl
  all_goals rename_i aop _ _; cases aop <;> first | exact absurd hd (by decide) | exact absurd h.1 (by decide) | exact .inr rfl

#trjitt_verify_axioms zero_faults
#trjitt_verify_axioms ovf_faults

/-- **A division**, with its two traps. -/
theorem At.div (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : divSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ (ir.getSlot u.pc).slotSpan = 1 ∧
      trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu := by
    revert hop; cases ir.getSlot u.pc <;> simp only [divSlot, Bool.false_eq_true, false_implies] <;> exact fun _ => ⟨rfl, rfl, rfl⟩
  have rel := A.live.rel
  rw [hc.1] at rel
  have h := sim_div_linked (sys := sys) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc
    X.cov.wf.operands (vers X).1 (by rw [A.pc]; exact hop) A.live.size (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  have stop : ∀ {vm : VmState} {q : Nat}, TrapStep base (image ir plan) ir sys st s .divByZeroOrOverflow vm n q →
      ∃ k t', StepN (oracleMachine H) k (s, g) (t', g) ∧ Stopped ir plan env base sp ra fb vm n q t' := fun T => by
    obtain ⟨-, k, t', hk, hb, ha, hf⟩ := T
    exact ⟨k, t', stepN_oracle H g hk, A.live.quietStop hb ha hf⟩
  have sites := trap_sites (sys := sys) X.cov.wf.operands (by rw [A.pc]; exact hop) (A.funded (by omega)) (A.num X) A.live.cold
  rw [A.pc] at sites
  rcases h with h | T | T
  · exact A.computed X H' hc.1 rfl (by rw [hc.2.1]; rw [A.pc] at h; exact h)
  · obtain ⟨k, t', run, S⟩ := stop T
    rcases zero_faults (ir := ir) (plan := plan) hop (sites.1 T.1) with hl | hl
    · exact A.halted X T.1 run (A.stub1 X hl hc.2.2) S A.pc (by decide)
    · exact A.halted X T.1 run (A.stub2 X hl (by decide) hc.2.2).1 S A.pc (by decide)
  · obtain ⟨k, t', run, S⟩ := stop T
    rcases ovf_faults (ir := ir) (plan := plan) hop (sites.2 T.1) with hl | hl
    · exact A.halted X T.1 run (A.stub1 X hl hc.2.2) S A.pc (by decide)
    · exact A.halted X T.1 run (A.stub2 X hl (by decide) hc.2.2).2 S A.pc (by decide)

/-! ### Memory -/

theorem memSlot_meta {op : IrOpView} (h : memSlot op = true) (cu : Nat) : op.maxCu = 1 ∧ op.slotSpan = 1 ∧ trapUsed op cu = cu + op.maxCu := by
  revert h; cases op <;> simp only [memSlot, Bool.false_eq_true, false_implies] <;> exact fun _ => ⟨rfl, rfl, rfl⟩

theorem At.operand (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) :
    (ir.getSlot st.vm.pc).operandOk ir.version ir.numSlots st.vm.pc = true := X.cov.wf.operands _ (A.num X)

/-- A load through the helper keeps every window whose base it does not write. -/
theorem _root_.Trjitt.Backend.Arm64SlowMem.Held.loaded {gs : List WindowGuardPlan} {st' : PackedIrState} {t' : ArmState} {dst : Reg} (hd : dst.toNat < 10) (h : Held ir.version env gs st s) (hwf : EnvWf env)
    (hq : SlowLoaded (gprOf dst) st s st' t') (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 64 ≤ (r (.GPR 31#5) s).toNat ∧ (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (hb : ∀ g ∈ gs, st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg) : Held ir.version env gs st' t' := by
  intro g hg
  obtain ⟨L, h1, h2⟩ := h g hg
  obtain ⟨hk, hm, -, -⟩ := hq
  refine ⟨L, by rw [hm]; exact mapped_below64 h1 hwf room (hx ▸ hk.mem), h2.keep ?_ (hb g hg) (by rw [hm]; exact extMemLayoutEq_refl _)⟩
  obtain ⟨-, n1, n2, n4⟩ := winRegOf_facts g.winSlot
  exact hk.gpr _ n1 n2 (by rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> decide) fun e => n4 ⟨dst.toNat, by omega⟩ (Option.some.inj e).symm

/-- **A load through the lookup helper.** -/
theorem At.ldx (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {w : MemWidth} {dst src : Reg} {off : Int16}
    (hop : ir.getSlot u.pc = .ldx w dst src off) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc := memSlot_meta (op := ir.getSlot u.pc) (by rw [hop]; rfl) u.cu
  have hok := A.operand X
  rw [A.pc, hop] at hok
  simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have rel := A.live.rel
  rw [hc.1] at rel
  have ext := H'.ext
  rw [hop, ← A.pc] at ext
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  obtain ⟨L, hp, hM⟩ := I.mapped
  have hst := I.stackRoom
  have htop := I.site.top
  have help := X.cov.fits.loadHelper (base := base) (by rw [(vers X).2]; exact X.cov.wf.noGaps) A.live.at'.1
  rw [(vers X).1] at help
  have h := ldx_slot_linked_oracle (sys := sys) (n := n) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc
    H g (by rw [A.pc]; exact hop) hok.1 hok.2 X.cov.wf.noGaps A.live.size (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size ext A.live.at' help
    hM X.wf A.live.ctx (congrArg BitVec.toNat A.live.fp) I.spAligned (by omega) hst.2 htop
  rcases h with ⟨x, t', k, h1, h6, h7, h8, h9⟩ | ⟨hs, k, t', hk, hpc, kept, -, L', -, hM'⟩
  · have hf1 := A.fund
    rw [hc.1] at hf1
    have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next, hop, ← A.pc]; exact h8
    obtain ⟨L', flat', -, hM'⟩ := h9.mapped
    have hreg : ∀ rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)), r (.GPR rn) t' = r (.GPR rn) s := by
      intro rn hrn
      have key : ∀ d : Fin 10, ∀ y ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
          y ≠ gprOf (UInt8.ofNat d.val) ∧ y ≠ xTmp1 ∧ y ≠ xTmp2 ∧ y ≠ xTmp3 ∧ y ≠ 18#5 := by decide
      obtain ⟨n1, n2, n3, n4, n5⟩ := key ⟨dst.toNat, hok.1⟩ rn hrn
      exact h9.kept rn (by simpa [UInt8.ofNat_toNat] using n1) n2 n3 n4 n5
    have h10 : (wrote st dst x (st.vm.pc + 1)).vm.getReg 10 = st.vm.getReg 10 :=
      vmState_getReg_setReg_ne _ dst 10 x (fun h => by rw [← h] at hok; exact absurd hok.1 (by decide))
    refine .on (c := 1) (by rw [A.pc]; exact Nat.le_of_eq hc.1.symm) (.inl ⟨h1, rfl⟩) h6 (lay_of_eq rfl) (by rw [A.pc, hc.2.1]; rfl) (cu_pred_toInt (by omega)) ?_
      fun gs hs hW hb => hW.afterRead hok.1 hM h9 rfl fun g hg => A.spares X hs (.inl ⟨h1, rfl⟩) (hb g hg)
    rw [A.pc, hc.1]
    exact A.live.afterOracle I F X.room hp flat' rfl rfl h10 hreg h9.above hM' h7 h8' (by simp [wrote, PackedIrState.setReg, VmState.setReg]) rfl
  · have hl := A.live
    rw [hc.1] at hl
    have hf : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.avLoad, .accessViolation, faultKindLoadAv, w.bytes.toUInt32)] := by rw [hop]; rfl
    exact A.halted X hs hk (A.stub1 X hf hc.2.2) (hl.storeStop X.room rfl rfl hpc kept hM'.ready) A.pc (by decide)

/-- **A store through the lookup helper**, whose callback may privatize an account. -/
theorem At.stored (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : memSlot (ir.getSlot u.pc) = true) (hst : loadSlot (ir.getSlot u.pc) = false) {arena : NativeArena} {o : Nat → Bool}
    (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s) (F : FramesOk ir plan o st.vm.frames) {L : HostLayout}
    (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid) {w : MemWidth} {addr : UInt64} {q : Nat}
    (hq : q = word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc))
    (hl : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.avStore, .accessViolation, faultKindStoreAv, w.bytes.toUInt32)])
    (h : OSlotStep H (StoreEff ir.version env L fb.toNat) base (image ir plan) ir st s g n (st.vm.pc + 1) q ∨
      StoreTrap H L fb.toNat base ir st s g w addr (wordOf (fin ir plan).2 (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.avStore)) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc := memSlot_meta hop u.cu
  have hlive := A.live
  rw [hc.1] at hlive
  rcases h with ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hs, k, t', hk, hpc, kept, -, L', -, hM⟩
  · have hf1 := A.fund
    rw [hc.1] at hf1
    have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next, ← hq]; exact h8
    refine .on (c := 1) (by rw [A.pc]; exact Nat.le_of_eq hc.1.symm) (.inl ⟨h1, rfl⟩) h6 h9.layout (by rw [h2, A.pc, hc.2.1]) (by rw [h3]; exact cu_pred_toInt (by omega)) ?_
      fun gs hs _ _ => absurd hs (by rw [A.pc]; exact store_not_held hop hst)
    rw [A.pc, hc.1]
    exact hlive.stored I F X.room hL h9 h7 h8' h4 h5
  · exact A.halted X hs hk (A.stub1 X hl hc.2.2) (hlive.storeStop X.room rfl rfl hpc kept hM.ready) A.pc (by decide)

theorem At.mem (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : memSlot (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc := memSlot_meta hop u.cu
  have hok := A.operand X
  have rel := A.live.rel
  rw [hc.1] at rel
  have ext := H'.ext
  rw [← A.pc] at ext
  have store : ∀ {arena : NativeArena} {o : Nat → Bool}, MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s →
      ∃ L : HostLayout, (∀ rid, L.flatPtr rid = arena.regionPtr rid) ∧ StoreHere H L fb.toNat base (fidWord ir plan 9) st.vm.mem s := fun I => by
    have help := X.cov.fits.storeHelper (base := base) (by rw [(vers X).2]; exact X.cov.wf.noGaps) A.live.at'.1
    rw [(vers X).1] at help
    exact I.storeHere X.serves help
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  cases ho : ir.getSlot u.pc <;> rw [ho] at hop <;> simp only [memSlot, Bool.false_eq_true] at hop
  case ldx w dst src off => rw [← ho]; exact A.ldx X g ho
  case stx w dst src off =>
    obtain ⟨L, hL, P⟩ := store I
    rw [A.pc, ho] at hok
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [A.pc, ho, ← A.pc] at ext
    have h := stx_slot_linked (n := n) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc H g P
      (by rw [A.pc]; exact ho) hok.1 hok.2 X.cov.wf.noGaps (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size ext A.live.at'
    rw [← ho]
    exact A.stored X g (by rw [ho]; rfl) (by rw [ho]; rfl) I F hL (by rw [ho, A.pc]) (by rw [ho]; rfl) h
  case stImm w dst off imm =>
    obtain ⟨L, hL, P⟩ := store I
    rw [A.pc, ho] at hok
    simp only [IrOpView.operandOk, rregOk, decide_eq_true_eq] at hok
    rw [A.pc, ho, ← A.pc] at ext
    have h := stImm_slot_linked (n := n) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc H g P
      (by rw [A.pc]; exact ho) hok X.cov.wf.noGaps (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size ext A.live.at'
    rw [← ho]
    exact A.stored X g (by rw [ho]; rfl) (by rw [ho]; rfl) I F hL (by rw [ho, A.pc]) (by rw [ho]; rfl) h

/-! ### Unchecked frame accesses -/

/-- **A store straight to its host address**, once its words have run. -/
theorem At.direct (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hc : (ir.getSlot u.pc).maxCu = 1 ∧ (ir.getSlot u.pc).slotSpan = 1)
    {arena : NativeArena} {o : Nat → Bool} (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s) (F : FramesOk ir plan o st.vm.frames)
    {L : HostLayout} {q : Nat} (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid) (hM : HostMem ir.version env L st.vm.mem fb.toNat s)
    (hq : q = word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc))
    (h : SlotStep (DirectEff ir.version env L fb.toNat) base (image ir plan) ir sys st s n (st.vm.pc + 1) q) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  obtain ⟨st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hf1 := A.fund
  rw [hc.1] at hf1
  have h8' : AtWord base (image ir plan) (word (after ir plan isl i si u)) t' := by rw [H'.next, ← hq]; exact h8
  refine .on (c := 1) (by rw [A.pc]; exact Nat.le_of_eq hc.1.symm) (.inl ⟨h1, rfl⟩) (stepN_oracle H g h6) h9.layout (by rw [h2, A.pc, hc.2]) (by rw [h3]; exact cu_pred_toInt (by omega)) ?_
    fun gs hs hW hb => hW.direct hM h9 fun g hg => A.spares X hs (.inl ⟨h1, rfl⟩) (hb g hg)
  rw [A.pc, hc.1]
  exact A.live.stored I F X.room hL h9.toStoreEff h7 h8' h4 h5

/-- **A fast-frame access**, for a guest whose frame lies in its stack. -/
theorem At.frame (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide)
    (hop : frameSlot ir.cfg.stackFrameSize (ir.getSlot u.pc) = true) (P : FramePos ir.cfg.stackFrameSize st) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ (ir.getSlot u.pc).slotSpan = 1 := by
    revert hop; cases ir.getSlot u.pc <;> simp only [frameSlot, Bool.false_eq_true, false_implies] <;> exact fun _ => ⟨rfl, rfl⟩
  have hok := A.operand X
  have rel := A.live.rel
  rw [hc.1] at rel
  have ext := H'.ext
  have hcu := A.funded (by omega)
  have hpc := A.num X
  have hver := vers X
  have hg := X.cov.wf.noGaps
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  have hst := I.stackRoom
  have here : Arm64OpSimAlu.Here base (image ir plan) u.buf (word u) s := ⟨rel.1, A.blk.wf, H'.size, A.live.at'⟩
  have he : ir.getSlot st.vm.pc = ir.getSlot u.pc := by rw [A.pc]
  rw [← he] at hop
  have hq : ∀ {op : IrOpView}, ir.getSlot st.vm.pc = op → word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc op =
      word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc) := by
    rintro _ rfl; rw [A.pc]
  have hfix : fixedFrame4K (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).ver
      (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).cfg = fixedFrame4K plan.version plan.cfg := rfl
  cases ho : ir.getSlot st.vm.pc <;> rw [ho] at hop hok <;> simp only [frameSlot, Bool.false_eq_true] at hop
  case fastFrameLoad mw dst off =>
    simp only [IrOpView.operandOk, wregOk, decide_eq_true_eq] at hok
    rw [← he, ho, ← A.pc] at ext
    have h := frameLoad_slot (sys := sys) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) ho hop hok hfix hg A.live.size hcu hpc
      A.live.cold rel A.blk.wf H'.size ext A.live.at' I P
    exact A.computed X H' hc.1 (hq ho) (by rw [hc.2, ← A.pc]; exact h)
  case fastFrameStoreReg mw src off =>
    simp only [IrOpView.operandOk, rregOk, decide_eq_true_eq] at hok
    rw [← he, ho, ← A.pc] at ext
    obtain ⟨o, hoff, hb, ha, L, hL, hM⟩ := I.frameAt P hop
    have hx : Arm64FrameHost.storeReg (gprOf src) s = (st.vm.getReg src).toBitVec := by
      have hne : gprOf src ≠ 31#5 := Arm64IsaLemmas.sbpfGpr_ne_31 hok
      unfold Arm64FrameHost.storeReg
      rw [ite_eq_right hne]
      exact boundaryReg rel hok
    refine A.direct X g hc I F hL hM (hq ho) (frameStore_slot (by have := I.room; omega) hg rel hoff P.writable I hL hM (FrameGuest.guest_frameStoreReg hcu hpc A.live.cold ho hg P.writable hoff) ?_)
    rw [← hx]
    exact frameStoreReg_host hfix hop hok here ha ext
  case fastFrameStoreImm mw off imm =>
    rw [← he, ho, ← A.pc] at ext
    obtain ⟨o, hoff, hb, ha, L, hL, hM⟩ := I.frameAt P hop
    exact A.direct X g hc I F hL hM (hq ho) (frameStore_slot (by have := I.room; omega) hg rel hoff P.writable I hL hM
      (FrameGuest.guest_frameStoreImm hcu hpc A.live.cold ho hg P.writable hoff) (frameStoreImm_host hfix hop here ha ext))

/-! ### Accesses through a held window -/

theorem winB_meta {g : WindowGuardPlan} {op : IrOpView} (h : winB g op = true) : op.maxCu = 1 ∧ op.slotSpan = 1 := by
  cases op <;> simp only [winB, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl⟩

/-- **A load or a store through a window** that a check of the slice found. -/
theorem At.window (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {gs : List WindowGuardPlan} {w : WindowGuardPlan}
    (V : PackedIrStateValid st) (W : Held ir.version env gs st s) (hw : w ∈ gs) (hop : winB w (ir.getSlot u.pc) = true) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc := winB_meta hop
  have hok := A.operand X
  have rel := A.live.rel
  rw [hc.1] at rel
  have ext := H'.ext
  have hcu := A.funded (by omega)
  have hpc := A.num X
  have hg := X.cov.wf.noGaps
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  obtain ⟨L, hL, hM⟩ := I.mapped
  have hst := I.stackRoom
  have here : Arm64OpSimAlu.Here base (image ir plan) u.buf (word u) s := ⟨rel.1, A.blk.wf, H'.size, A.live.at'⟩
  have he : ir.getSlot st.vm.pc = ir.getSlot u.pc := by rw [A.pc]
  rw [← he] at hop
  have hq : ∀ {op : IrOpView}, ir.getSlot st.vm.pc = op → word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc op =
      word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (ir.getSlot u.pc) := by
    rintro _ rfl; rw [A.pc]
  obtain ⟨f1, f2, f3, -⟩ := winRegOf_facts w.winSlot
  cases ho : ir.getSlot st.vm.pc <;> rw [ho] at hop hok <;> simp only [winB, Bool.false_eq_true] at hop
  case fastWinLoad ws mw dst b off d =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
    obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := hop
    simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [← he, ho, ← A.pc] at ext
    have h := winLoad_slot (sys := sys) (n := n) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) W hw ho h3 h4 (by omega) hg V A.live.size hcu hpc
      A.live.cold rel A.blk.wf H'.size ext A.live.at'
    exact A.computed X H' hc.1 (hq ho) (by rw [hc.2, ← A.pc]; exact h)
  case fastWinStoreReg ws mw b src off d =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩ := hop
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hs : src.toNat < 11 := by omega
    rw [← he, ho, ← A.pc] at ext
    have hx : Arm64FrameHost.storeReg (gprOf src) s = (st.vm.getReg src).toBitVec := by
      have hne : gprOf src ≠ 31#5 := Arm64IsaLemmas.sbpfGpr_ne_31 hs
      unfold Arm64FrameHost.storeReg
      rw [ite_eq_right hne]
      exact boundaryReg rel hs
    refine A.direct X g hc I F hL hM (hq ho) (winStore_slot hM (W.at hw hM.mapped) h3 h4 h5 hg rel (by omega) I (fun m' h => X64OpSimMem.guest_fastWinStoreReg hcu hpc A.live.cold ho hg V h) ?_)
    rw [← hx]
    exact Arm64FrameHost.storeScaled_host f1 f2 (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 hs) here ext
  case fastWinStoreImm ws mw b off d imm =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩ := hop
    rw [← he, ho, ← A.pc] at ext
    exact A.direct X g hc I F hL hM (hq ho) (winStore_slot hM (W.at hw hM.mapped) h3 h4 h5 hg rel (by omega) I (fun m' h => X64OpSimMem.guest_fastWinStoreImm hcu hpc A.live.cold ho hg V h)
      (Arm64OpSimFrame.storeScaledImm_host f1 f2 f3 here ext))

/-- **A slot behind the window checks of its slice.** -/
theorem At.held (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {gs : List WindowGuardPlan} (V : PackedIrStateValid st)
    (W : Held ir.version env gs st s) (hop : heldSlot ir.cfg.stackFrameSize gs (ir.getSlot u.pc) = true) (P : HasFrames ir → FramePos ir.cfg.stackFrameSize st) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  have h := hop
  unfold heldSlot at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact A.alu X g h
  · exact A.macro X g h
  · exact A.frame X g h (P ⟨u.pc, by rw [← A.pc]; exact A.num X, h⟩)
  · obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h
    exact A.window X g V W hw h
  · exact A.div X g h
  · generalize ho : ir.getSlot u.pc = op at h
    cases op <;> simp only [loadSlot, Bool.false_eq_true] at h
    rw [← ho]; exact A.ldx X g ho
  · exact A.condMacro X g h

/-! ### The end of a block -/

/-- A transfer of control is the last slot of its block: nothing of the debit is left behind it. -/
theorem At.last (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (ht : (ir.getSlot u.pc).isBlockTerminator = true) :
    u.pc + (ir.getSlot u.pc).slotStride = plan.blocks[i]!.endPc.toNat ∧ n = 0 := by
  have e := (X.cov.leads A.blk.lt).ends X.cov.heads X.cov.wf.operands A.blk.strides A.lt ht
  refine ⟨e, ?_⟩
  have h1 := A.rest
  have h2 := A.blk.cost
  rw [blockCuSum_of_lt ir A.lt, blockCuSum_of_ge ir (cur := u.pc + (ir.getSlot u.pc).slotStride) (by omega)] at h2
  omega

/-- The word behind a block's last slot. -/
theorem At.behind_eq (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (hm : opSlotStride (ir.getSlot u.pc) = (ir.getSlot u.pc).slotSpan ∧ (ir.getSlot u.pc).slotStride = (ir.getSlot u.pc).slotSpan)
    (ht : (ir.getSlot u.pc).isBlockTerminator = true) : behind ir plan i = word (after ir plan isl i si u) := by
  have e := (A.last X ht).1
  have S := A.blk.shape
  have hs := A.inS
  have r := A.blk.rest hs
  have epc := (after_buf (isl := isl) hs A.one).2.2.1
  rw [hm.1, ← hm.2, e] at epc
  have hl : si + 1 = plan.blocks[i]!.slices.size := by
    rcases S.next with ⟨-, h, -⟩ | ⟨h, -⟩
    · have := strides_next (A.blk.strides.tail (S.lead.trans S.run) (Nat.le_of_lt hs)) hs
      omega
    · exact h
  have hd : after ir plan isl i si u = sliceOut ir plan isl.islandId i t si := r.over (by have := S.le; omega)
  unfold behind word lastAt
  rw [← A.blk.pick, hd]
  dsimp only
  rw [← slots_last isl.islandId i t hl, slots_next isl.islandId i t (last_keeps A.blk.lt hl)]

/-! ### Calls -/

/-- A slot that only branches to its stub: an empty slot, or a call to a target the verifier would not let run. -/
theorem At.invalid (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide)
    (he : ∀ tr mc?, emitOpToBuf u.buf (slotEnv ir plan isl.islandId i tr mc?) u.pc (ir.getSlot u.pc) = emitBToTarget u.buf tr.invalidCall)
    (hl : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.invalidCall, .invalidCallTarget, faultKindUnsupported, 0)])
    (hu : trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu) (hc : (ir.getSlot u.pc).maxCu = 1)
    (hs : stepPackedIr ir sys st = .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) {N next j : Nat} :
    StepRes ir plan H base sp ra fb st g s N next j := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have ext := H'.ext
  rw [he] at ext
  have L := A.live
  rw [hc] at L
  have lk := relocOk_link (i := word u) (len := 1) (op := encodeB 0#26) (kind := fixupB26) X.cov.reloc ext rfl H'.size (Nat.le_refl _) (by omega) (by decide)
  obtain ⟨k, t', hk, hf, ha⟩ := run_b (base := base) ⟨L.rel.1, A.blk.wf, H'.size, L.at'⟩ ext lk
  refine A.halted X hs (stepN_oracle H g hk) (A.stub1 X hl hu) (L.quietStop ?_ ha (quietFrame hf (keeps_zero (fun _ => True)).2.2 rfl)) A.pc (by decide)
  exact boundary_kept L.rel rfl rfl hf.err fun rn _ _ _ _ => hf.gpr rn (by simp)

/-- **A direct call**, at any depth. -/
theorem At.call (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {tgt : UInt32}
    (hop : ir.getSlot u.pc = .callImm tgt) (P : HasFrames ir → FramePos ir.cfg.stackFrameSize st)
    (Pc : HasFrames ir → ∀ f, stepPackedIr ir sys st = .cont (called ir st f) → FramePos ir.cfg.stackFrameSize (called ir st f)) {next j : Nat} : StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) next j := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu ∧ (ir.getSlot u.pc).isBlockTerminator = true ∧
    (ir.getSlot u.pc).slotStride = 1 := by rw [hop]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hcu := A.funded (by omega)
  have hpc := A.num X
  have hop' : ir.getSlot st.vm.pc = .callImm tgt := by rw [A.pc]; exact hop
  by_cases hv : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = true
  · have hi : (baseEnv ir plan).isInvalidCallImm tgt = true := hv
    refine A.invalid X g (fun tr mc? => ?_) ?_ hc.2.1 hc.1 ?_
    · rw [hop]
      unfold emitOpToBuf
      exact ite_eq_left hi
    · rw [hop]
      unfold slotFaults
      exact ite_eq_left hi
    · rw [stepPackedIr_hot hcu hpc A.live.cold hop']
      simp only [stepOpView, hv, ↓reduceIte]
  have hv := Bool.eq_false_iff.mpr hv
  have hcalls := X.cov.calls hpc hop'
  obtain ⟨hend, h0⟩ := A.last X hc.2.2.1
  subst h0
  have ext := H'.ext
  rw [hop, ← A.pc] at ext
  have rel := A.live.rel
  rw [hc.1] at rel
  obtain ⟨arena, o0, I0, F⟩ := A.live.inv
  rw [hcalls] at I0
  have I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) true fb (stk ir plan base (marked o0 st.vm.frames.size false)) st s := Arm64Call.MemInv.mark I0 false
  have hw := X.cov.wf
  have hver := vers X
  have hbe := A.behind_eq X (by rw [hop]; exact ⟨rfl, rfl⟩) hc.2.2.1
  obtain ⟨cfgS, -, hp⟩ := X.cov.plan_eq
  cases hmk : Arm64MemCall.callKeyAt ir plan.blocks[i]!.startPc.toNat u.pc tgt with
  | none =>
    have hmc : (slotMc ir plan i u).1 = none := by
      unfold slotMc slotMemCall
      rw [hop]
      dsimp only
      rw [hmk]
      rfl
    have hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64 := by
      have := hw.frameSize_lt
      unfold callStackBumpBytes
      (repeat' split) <;> omega
    have hlen : measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (.callImm tgt) =
        measureCallPushWords ir.version ir.cfg + 2 := by
      unfold measureOpWords
      rw [← hver.1, ← hver.2]
      simp only [show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).isInvalidCallImm tgt = false from hv,
        Bool.false_eq_true, ↓reduceIte,
        show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).memCallStubOf u.pc = none from hmc]
      rfl
    rw [H'.next, hop, hlen] at hbe
    -- the word the callee returns to
    have e : emitOpToBuf u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc (.callImm tgt) =
        (emitBlToTarget (emitCallPushToBuf u.buf plan.version plan.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth)
          (pcToBlk ir plan tgt.toNat)).emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7) := by
      unfold emitOpToBuf
      simp only [show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).isInvalidCallImm tgt = false from hv,
        Bool.false_eq_true, ↓reduceIte,
        show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).memCallStubOf st.vm.pc = none from hmc]
      rfl
    have site : RetSite ir plan (st.vm.pc + 1) i := by
      have ext' := ext
      rw [e] at ext'
      have hle := ext'.bytesPrefix.1
      rw [emitArm64Word_size] at hle
      have g : Grew u.buf (emitBlToTarget (emitCallPushToBuf u.buf plan.version plan.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth)
        (pcToBlk ir plan tgt.toNat)) := inferInstance
      refine ⟨A.blk.lt, by rw [A.pc]; omega, ⟨_, rfl, .inl ⟨tgt, by rw [A.pc]; exact hop⟩⟩, _, g.wf (Nat.lt_of_le_of_lt (by omega) X.cov.fits.code) A.blk.wf, ?_, ext'⟩
      rw [hbe, emitBlToTarget_size, emitCallPushToBuf_size, H'.size, hver.1, hver.2]; omega
    have hret := site.addr hp hw.numSlots_lt base
    rw [hbe] at hret
    have h := Arm64CallDivDriver.call_slot_linked (sys := sys) (n := 0) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc hop' hv hv hmc
      hver.1 hver.2 (Nat.lt_trans hw.callDepth_lt (by decide)) hbump (Nat.le_trans (push_le _ _) (by decide)) A.live.size hcu hpc A.live.cold rel A.blk.wf H'.size ext A.live.at' I
      (ite_eq_left rfl) (X.deep hcalls) (by show retAt ir plan base _ = _; rw [hret]; congr 1)
    rcases h with ⟨hg, k, t', hk, hb, ha, I', hm⟩ | T
    · have htn : tgt.toNat < ir.numSlots := by simpa using (Bool.or_eq_false_iff.mp hv).1
      refine .jump (c := 1) (st' := called ir st tgt.toNat) (by rw [A.pc]; exact hc.1.symm) (.inl ⟨hg, rfl⟩) (stepN_oracle H g hk) (extMemLayoutEq_refl _) (by rw [A.pc]; exact hc.2.2.1) ?_ htn ?_
      · show tgt.toNat ∈ _
        rw [hop']
        show _ ∈ (if ir.getSlot tgt.toNat == .empty then _ else _)
        rw [(Bool.or_eq_false_iff.mp hv).2]
        exact List.mem_cons_self
      · rw [hc.1]
        have hsp := I.stackRoom
        exact ⟨hb, ha, ⟨arena, _, by rw [hcalls]; exact I', F.push hcalls (f := callerFrame st (st.vm.pc + 1)) site.back⟩, Caller.congr A.live.caller (fun x h1 _ => hm x (by omega)),
          Nat.le_trans A.live.size (Nat.le_of_eq (called_size _ _).symm), rfl⟩
    · have hf : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.callDepth, .callDepthExceeded, faultKindNone, 0)] := by
        rw [hop]
        unfold slotFaults
        exact ite_eq_right (by rw [show (baseEnv ir plan).isInvalidCallImm tgt = _ from hv]; decide)
      obtain ⟨hs, k, t', hk, hb, ha, hf'⟩ := T
      exact A.halted X hs (stepN_oracle H g hk) (A.stub1 X hf hc.2.1) (A.live.quietStop hb ha hf') A.pc (by decide)
  | some k =>
    have hcal : k.callee = tgt := by
      cases k with
      | mem k => exact (Arm64MemCallSim.callKeyAt_sound hmk).1
      | multi3 f q off => exact (Arm64MemCallSim.callKeyAt_multi3 hmk).1
    have hmc_ex : ∃ stubId : UInt32, (slotMc ir plan i u).1 = some stubId ∧
        ⟨stubId, k⟩ ∈ (after ir plan isl i si u).memCalls.toList := by
      rw [after_memCalls (isl := isl) A.inS A.one]
      unfold slotMc slotMemCall
      rw [hop]
      dsimp only
      rw [hmk]
      unfold Arm64MemCall.allocMemCall
      dsimp only
      cases hf : Arm64MemCall.findMemCall u.memCalls k with
      | some tid =>
        refine ⟨tid, rfl, ?_⟩
        unfold Arm64MemCall.findMemCall at hf
        cases hq : u.memCalls.find? (fun e => e.key == k) with
        | none => rw [hq] at hf; cases hf
        | some x =>
          rw [hq] at hf; cases hf
          have hmem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hq)
          have hxk : x.key = k := by have e := Array.find?_some hq; exact beq_iff_eq.mp e
          cases x; dsimp only at hxk; subst hxk; exact hmem
      | none =>
        refine ⟨_, rfl, ?_⟩
        simp only [Array.toList_push]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨stubId, hmc, hmemStub⟩ := hmc_ex
    obtain ⟨cs, gcs, hcsOff, xStub, -⟩ := H'.memCalls _ hmemStub
    change CodeBufExtends (Arm64MemCall.emitArm64MemCallStub cs.buf (pcToBlk ir plan k.callee.toNat) k) (fin ir plan).1 at xStub
    rw [hcal] at xStub
    have hszStub : cs.buf.bytes.size = 4 * wordOf (fin ir plan).2 stubId := by
      have gStub : Grew cs.buf (Arm64MemCall.emitArm64MemCallStub cs.buf (pcToBlk ir plan tgt.toNat) k) := inferInstance
      exact word_of_offset gcs.al hcsOff (Nat.le_trans gStub.le xStub.bytesPrefix.1) X.cov.fits.code
    have hlen : measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) u.pc (.callImm tgt) =
        depthWords ir.cfg + 3 := by
      unfold measureOpWords
      rw [← hver.2]
      simp only [show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).isInvalidCallImm tgt = false from hv,
        Bool.false_eq_true, ↓reduceIte,
        show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).memCallStubOf u.pc = some stubId from hmc]
      rfl
    rw [H'.next, hop, hlen] at hbe
    have e : emitOpToBuf u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc (.callImm tgt) =
        Arm64MemCallSim.memCallSiteBuf u.buf ir.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth stubId := by
      unfold emitOpToBuf
      simp only [show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).isInvalidCallImm tgt = false from hv,
        Bool.false_eq_true, ↓reduceIte,
        show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).memCallStubOf st.vm.pc = some stubId from hmc]
      rw [show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).cfg = ir.cfg from hver.2]
      rfl
    have extSite : CodeBufExtends (Arm64MemCallSim.memCallSiteBuf u.buf ir.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth stubId) (fin ir plan).1 :=
      e ▸ ext
    have site : RetSite ir plan (st.vm.pc + 1) i := by
      have hle := extSite.bytesPrefix.1
      rw [emitArm64Word_size] at hle
      have g : Grew u.buf (emitBlToTarget
          ((Arm64MemCall.emitCallDepthCheckToBuf u.buf ir.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth).emitArm64Word
            (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
          stubId) := inferInstance
      refine ⟨A.blk.lt, by rw [A.pc]; omega, ⟨_, rfl, .inl ⟨tgt, by rw [A.pc]; exact hop⟩⟩,
        emitBlToTarget
          ((Arm64MemCall.emitCallDepthCheckToBuf u.buf ir.cfg (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth).emitArm64Word
            (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
          stubId,
        g.wf (Nat.lt_of_le_of_lt (by omega) X.cov.fits.code) A.blk.wf, ?_, extSite⟩
      rw [hbe, emitBlToTarget_size, emitArm64Word_size, Arm64MemCall.emitCallDepthCheckToBuf_size,
        (Arm64MemCallSim.emitCallDepthCheckToBuf_eq u.buf ir.cfg stubId).2, H'.size]
      omega
    have hret := site.addr hp hw.numSlots_lt base
    rw [hbe] at hret
    have hsite : retAt ir plan base (st.vm.pc + 1) = wordAddr base (word u + depthWords ir.cfg + 2) := by rw [hret]; congr 1
    have h : Arm64MemCallSim.SiteOutcome base (applyArm64Fixups (fin ir plan).1 (fin ir plan).2) (fin ir plan).2 ir sys arena env
        (fixedFrame4K plan.version plan.cfg) fb (stk ir plan base (marked o0 st.vm.frames.size false)) (word u) tgt
        (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.callDepth (pcToBlk ir plan tgt.toNat) st s := by
      cases k with
      | mem k =>
        obtain ⟨hcal, hsh, hbum, hgap, hfs, _, _⟩ := Arm64MemCallSim.callKeyAt_sound hmk
        exact Arm64MemCallSim.memCall_slot_linked H X.cov.reloc hcal hsh hbum hgap hfs hop'
          (Nat.lt_trans hw.callDepth_lt (by decide)) A.live.size hcu hpc A.live.cold rel
          A.blk.wf H'.size extSite A.live.at' gcs.wf hszStub rfl xStub I (ite_eq_left rfl)
          (X.deep hcalls) hsite
      | multi3 f q off =>
        obtain ⟨-, hoff, cert, hcfg, hval, entry⟩ := Arm64MemCallSim.callKeyAt_multi3 hmk
        have hfs : ir.cfg.stackFrameSize = 4096 := by
          simp only [Arm64MemCall.multi3Cfg, Bool.and_eq_true, beq_iff_eq] at hcfg
          exact hcfg.1.2
        have hF : HasFrames ir := by
          refine ⟨tgt.toNat, by simpa using (Bool.or_eq_false_iff.mp hval).1, ?_⟩
          rw [hfs]
          revert entry
          cases ir.getSlot tgt.toNat <;> simp only [Arm64MemCall.frameEntry, Bool.false_eq_true, false_implies]
          rename_i mw _ _
          cases mw <;> first | exact id | exact fun h => absurd (show false = true from h) (by decide)
        exact Arm64FundedStub.multi3_slot_linked X.cov.reloc hw.operands (by rw [hver.1, hver.2]) cert hcfg hoff hval hop' A.live.size hcu hpc A.live.cold rel
          A.blk.wf H'.size extSite A.live.at' gcs.wf hszStub rfl xStub I (ite_eq_left rfl) (X.deep hcalls) hsite
          (hfs ▸ P hF) (hfs ▸ Pc hF tgt.toNat)
    rcases h with ⟨n', steps, st1, stF, t', htook, hpath, hk, hside, hlay, hpcF, hfrF, hszF, hcoldF, hbF, haF, IF', habove⟩ | ⟨hg, steps, t', hk, hb, ha, I', hm⟩ | T
    · refine .answered (c := 1) (n' := n') (i := i) (st1 := st1) (stF := stF)
        (by rw [A.pc]; exact hc.1.symm) htook hpath (stepN_oracle H g hk) hside hlay
        (by rw [A.pc]; exact hc.2.2.1) (by rw [hpcF]; exact site) ?_
      rw [hc.1]
      have hsp := I.stackRoom
      have F' : FramesOk ir plan (marked o0 st.vm.frames.size false) stF.vm.frames := by
        rw [hfrF]
        refine ⟨F.leaf, fun j hj => ?_⟩
        show BackTo ir plan (if j = st.vm.frames.size then false else o0 j) st.vm.frames[j].returnPc
        rw [ite_eq_right (Nat.ne_of_lt hj)]
        exact F.sites j hj
      refine ⟨hbF, ?_, ⟨arena, _, by rw [hcalls]; exact IF', F'⟩,
        Caller.congr A.live.caller (fun x h1 h2 => habove x (by omega) (by have := X.room; omega)),
        Nat.le_trans A.live.size (Nat.le_of_eq hszF.symm), hcoldF⟩
      rw [hbe]
      exact (show word u + depthWords ir.cfg + 3 = word u + (depthWords ir.cfg + 3) by omega) ▸ haF
    · have htn : tgt.toNat < ir.numSlots := by simpa using (Bool.or_eq_false_iff.mp hv).1
      refine .jump (c := 1) (st' := called ir st tgt.toNat) (by rw [A.pc]; exact hc.1.symm)
        (.inl ⟨hg, rfl⟩) (stepN_oracle H g hk) (extMemLayoutEq_refl _)
        (by rw [A.pc]; exact hc.2.2.1) ?_ htn ?_
      · show tgt.toNat ∈ _
        rw [hop']
        show _ ∈ (if ir.getSlot tgt.toNat == .empty then _ else _)
        rw [(Bool.or_eq_false_iff.mp hv).2]
        exact List.mem_cons_self
      · rw [hc.1]
        have hsp := I.stackRoom
        exact ⟨hb, ha, ⟨arena, _, by rw [hcalls]; exact I', F.push hcalls (f := callerFrame st (st.vm.pc + 1)) site.back⟩,
          Caller.congr A.live.caller (fun x h1 _ => hm x (by omega)),
          Nat.le_trans A.live.size (Nat.le_of_eq (called_size _ _).symm), rfl⟩
    · have hf : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.callDepth, .callDepthExceeded, faultKindNone, 0)] := by
        rw [hop]
        unfold slotFaults
        exact ite_eq_right (by rw [show (baseEnv ir plan).isInvalidCallImm tgt = _ from hv]; decide)
      obtain ⟨hs, steps, t', hk, hb, ha, hf'⟩ := T
      exact A.halted X hs (stepN_oracle H g hk) (A.stub1 X hf hc.2.1) (A.live.quietStop hb ha hf') A.pc (by decide)

/-- **An indirect call**, at any depth and for every value of the register. -/
theorem At.callReg (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hcr : CallxLive ir plan) {reg : Reg}
    (hop : ir.getSlot u.pc = .callReg reg) {next j : Nat} : StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) next j := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu ∧ (ir.getSlot u.pc).isBlockTerminator = true ∧
    (ir.getSlot u.pc).slotStride = 1 := by rw [hop]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hcu := A.funded (by omega)
  have hpc := A.num X
  have hop' : ir.getSlot st.vm.pc = .callReg reg := by rw [A.pc]; exact hop
  have hcalls := (X.cov.callx hpc hop').2
  obtain ⟨hend, h0⟩ := A.last X hc.2.2.1
  subst h0
  have hok := A.operand X
  rw [hop'] at hok
  simp only [IrOpView.operandOk, rregOk, decide_eq_true_eq] at hok
  have ext := H'.ext
  rw [hop, ← A.pc] at ext
  have rel := A.live.rel
  rw [hc.1] at rel
  obtain ⟨arena, o0, I0, F⟩ := A.live.inv
  rw [hcalls] at I0
  have I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) true fb (stk ir plan base (marked o0 st.vm.frames.size false)) st s := Arm64Call.MemInv.mark I0 false
  have hw := X.cov.wf
  have hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64 := by
    have := hw.frameSize_lt
    unfold callStackBumpBytes
    (repeat' split) <;> omega
  have hver := vers X
  have hbe := A.behind_eq X (by rw [hop]; exact ⟨rfl, rfl⟩) hc.2.2.1
  obtain ⟨em, mm⟩ := callReg_emit u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc reg
  rw [H'.next, hop, ← A.pc] at hbe
  have hpush := push_le plan.version plan.cfg
  unfold measureCallPushWords at hpush
  have hD : depthWords plan.cfg ≤ 6 := by have := mov_le (UInt64.ofNat (maxDepth plan.cfg)); unfold depthWords; split <;> omega
  have hlen : measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc (.callReg reg) ≤ slack := by
    rw [mm]
    show depthWords plan.cfg + 5 + measureCallFrameWords plan.version plan.cfg + 2 ≤ 32
    omega
  have site : RetSite ir plan (st.vm.pc + 1) i := by
    have ext' := em ▸ ext
    have hz := congrArg (fun b : CodeBuf => b.bytes.size) em
    simp only [emitOpToBuf_size, H'.size] at hz
    refine ⟨A.blk.lt, by rw [A.pc]; omega, ⟨_, rfl, .inr ⟨reg, by rw [A.pc]; exact hop⟩⟩, _, ?_, ?_, ext'⟩
    · have hle := ext'.bytesPrefix.1
      rw [emitArm64Word_size] at hle
      haveI gd : ∀ (b : CodeBuf) (c : AgaveConfig) (t : UInt32), Grew b (depthGuard b c t) := fun b c t => by unfold depthGuard; infer_instance
      have go : ∀ {b' : CodeBuf}, Grew u.buf b' → b'.bytes.size < 2 ^ 32 → CodeBufFixupsWf b' := fun g h => g.wf h A.blk.wf
      exact go inferInstance (Nat.lt_of_le_of_lt (Nat.le_of_add_right_le hle) X.cov.fits.code)
    · rw [emitArm64Word_size] at hz
      rw [hbe]; omega
  obtain ⟨cfgS, -, hp⟩ := X.cov.plan_eq
  have hret := site.addr hp hw.numSlots_lt base
  rw [hbe] at hret
  obtain ⟨⟨bh, off, wh, ph, xh, hoff⟩, -⟩ := X.cov.fits.callx X.cov.reloc hcr.1
  rw [hver.2] at xh
  have P := X.cov.fits.pcTable X.cov.reloc hcr.1 X.img X.wf
  have T := X.cov.table hcr
  obtain ⟨hb0, hbfit⟩ := X.place hcr.1
  have h := callReg_slot_linked (sys := sys) (n := 0) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1)
    X.cov.reloc H g hop' hok hver.1 hver.2 (Nat.lt_trans hw.callDepth_lt (by decide)) hbump (Nat.lt_trans hw.slots_lt (by decide)) hlen A.live.size hcu hpc A.live.cold rel
    A.blk.wf H'.size ext A.live.at' hb0 hbfit (table := fid plan 13) (cold := fid plan 27) wh ph xh hoff (pcTable_ready P I) I (ite_eq_left rfl) (X.deep hcalls) hret
  have hf : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.callDepth, .callDepthExceeded, faultKindNone, 0), (.invalidCall, .invalidCallTarget, faultKindNone, 0)] := by
    rw [hop]; rfl
  obtain ⟨S1, S2⟩ := A.stub2 X hf (by decide) hc.2.1
  obtain ⟨bC, E⟩ := X.epilogue
  have trap : ∀ {tr : UInt32} {code : ExitCode}, code ≠ .syscallAbort → FaultAt ir plan isl.islandId ⟨tr, u.pc, 0, code, faultKindNone, 0⟩ →
      CallTrap base (image ir plan) ir sys st s code { st.vm with cu := st.vm.cu - 1 } 0 (wordOf (fin ir plan).2 tr) →
      StepRes ir plan H base sp ra fb st g s (0 + (ir.getSlot u.pc).maxCu) next j := fun hcode F T => by
    have S := X.cov.fits.fault_here X.cov.reloc X.img X.wf F (Nat.zero_lt_succ _)
    dsimp only at S
    rw [← A.pc] at S
    have hn := hw.numSlots_lt
    obtain ⟨hs, k, t', hk, hh⟩ := callReg_ends E T S hcode (by decide) (by show st.vm.pc < _; omega) I A.live.caller
    exact .halt hs (stepN_oracle H g hk) (.of_haltRel hh)
  rcases h with ⟨tgt, hsl, hg, k, t', hk, hb, hl, land, I', hm⟩ | T1 | T2
  · have htn : tgt < ir.numSlots := by
      unfold callxSlot at hsl
      split at hsl
      · cases hsl
      split at hsl
      · cases hsl
      · injection hsl with hsl; omega
    have hsp := I.stackRoom
    have cal : Caller env.ctx sp ra fb t'.mem := Caller.congr A.live.caller (fun x h1 _ => hm x (by omega))
    have size : 11 ≤ (called ir st tgt (!ir.isLeader tgt)).vm.regs.size := Nat.le_trans A.live.size (Nat.le_of_eq (called_size _ _).symm)
    have fr : FramesOk ir plan _ (called ir st tgt (!ir.isLeader tgt)).vm.frames := F.push hcalls (f := callerFrame st (st.vm.pc + 1)) site.back
    have hmc : 1 = (ir.getSlot st.vm.pc).maxCu := by rw [A.pc]; exact hc.1.symm
    cases hld : ir.isLeader tgt with
    | false =>
      rw [hld] at hg hb I' size fr
      exact .middle hmc (.inl ⟨hg, rfl⟩) hk (extMemLayoutEq_refl _) hcr ⟨hb, hl, land, ⟨arena, _, by rw [hcalls]; exact I', fr⟩, cal, size, htn, ⟨hld, rfl⟩⟩
    | true =>
      rw [hld] at hg hb I' size fr
      obtain ⟨hts, bid, hbid, hbl, hst⟩ := T.leader tgt htn hld
      have B := Arm64ProgramSim.Fits.pick X.cov.fits hbl
      have hB := X.cov.fits.base
      have hids : bid.toNat < (fin ir plan).2.size := by
        have := (cold_goes ir plan (by omega)).keeps.offs.size
        have := (finish_le ir plan (cold ir plan)).2
        have e0 : (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size := Array.size_replicate
        have : (cur (start ir plan)).2.size ≤ (cur (cold ir plan)).2.size := by assumption
        have h5 : (cur (cold ir plan)).2.size ≤ (fin ir plan).2.size := by assumption
        omega
      have ew : tableWord ir plan tgt = (fin ir plan).2[bid.toNat]! := by
        unfold tableWord pcWord
        rw [ite_eq_left hts, hbid]
        exact ite_eq_left hids
      have hbz : (pickAt ir plan bid.toNat).2.buf.bytes.size ≤ (fin ir plan).1.bytes.size := by
        have k := keeps_block ir plan (X := 2 ^ 32) (pickAt ir plan bid.toNat).1.islandId (pickAt ir plan bid.toNat).1.endBlk bid.toNat (pickAt ir plan bid.toNat).2 (apart_max plan hB hbl)
        exact Nat.le_trans k.buf.le B.ext.bytesPrefix.1
      have hsm := T.small
      have hal := B.al
      have eK : (tableWord ir plan tgt).toBitVec.toNat = 4 * wordOf (fin ir plan).2 bid.toNat.toUInt32 := by
        rw [ew, show bid.toNat.toUInt32 = bid from UInt32.ofNat_toNat ..]
        unfold wordOf
        rw [B.here]
        show (pickAt ir plan bid.toNat).2.buf.bytes.size.toUInt32.toNat = _
        rw [small_id (by omega)]; omega
      have hlt31 : 4 * wordOf (fin ir plan).2 bid.toNat.toUInt32 < 2 ^ 31 := by
        rw [← eK, ew, B.here]
        show (pickAt ir plan bid.toNat).2.buf.bytes.size.toUInt32.toNat < _
        rw [small_id (by omega)]; omega
      refine .enter (i := bid.toNat) hmc (.inl ⟨hg, rfl⟩) hk (extMemLayoutEq_refl _) (by rw [hop']; rfl) hbl hst.symm ?_
      rw [hc.1]
      exact ⟨hb, ⟨hl, land.leader eK hlt31⟩, ⟨arena, _, by rw [hcalls]; exact I', fr⟩, cal, size, rfl⟩
  · exact trap (by decide) S1 T1
  · exact trap (by decide) S2 T2

/-! ### Exit -/

/-- The frame of a call the stepper made, unwound. -/
theorem resumed_of {arena : NativeArena} {o : Nat → Bool} {t : ArmState} (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) true fb (stk ir plan base o) st s)
    (F : FramesOk ir plan o st.vm.frames) (hcalls : plan.hasInternalCalls = true) (hcr : CallxLive ir plan) (hd : 0 < st.vm.frames.size) (ho : o (st.vm.frames.size - 1) = true)
    (back : st.vm.frames.back!.returnPc ≤ ir.numSlots ∧ (st.vm.frames.back!.returnPc < ir.numSlots → ir.isLeader st.vm.frames.back!.returnPc = true))
    (C : Caller env.ctx sp ra fb s.mem) (hz : 11 ≤ (returned st st.vm.frames.back!).vm.regs.size) (rel : Boundary s st (0 + 1)) (code : CodeBuf.LoadedArm64 t base (image ir plan))
    (U : Unwound s t) (hsize : 11 ≤ st.vm.regs.size) : Resumed ir plan env base sp ra fb (returned st st.vm.frames.back!) t := by
  obtain ⟨n', hn⟩ : ∃ n', st.vm.frames.size = n' + 1 := ⟨st.vm.frames.size - 1, by omega⟩
  have back' : st.vm.frames.back! = st.vm.frames[n']'(by omega) := by simp [Array.back!, hn]
  have Fr := F.pop
  generalize st.vm.frames.back! = cf at *
  rw [hn, Nat.add_sub_cancel] at ho
  have e1 : (stk ir plan base o).span n' = 80 := by unfold Stk.span; rw [show (stk ir plan base o).out n' = true from ho]; rfl
  have e2 : (stk ir plan base o).linkAt n' = 64 := by unfold Stk.linkAt; rw [show (stk ir plan base o).out n' = true from ho]; rfl
  have spF : r (.GPR 31#5) s = frameAt (stk ir plan base o) fb n' := by rw [I.inv.sp, hn]; rfl
  have Fs := I.inv.chain.saved n' (by omega)
  rw [← back'] at Fs
  have lk := I.inv.chain.link n' (by omega)
  rw [ite_eq_left hn.symm, ← back', show (stk ir plan base o).addr n' cf.returnPc = stepAt ir plan base from by unfold Stk.addr; rw [show (stk ir plan base o).out n' = true from ho]; rfl] at lk
  have sl := I.inv.chain.slot n' (by omega) ho
  rw [← back'] at sl
  have rdm : ∀ n a, read_mem_bytes n a t = read_mem_bytes n a s := read_mem_bytes_of_mem_eq U.mem
  have u6 := U.r6; have u7 := U.r7; have u8 := U.r8; have u9 := U.r9; have u10 := U.r10; have utop := U.top
  rw [spF] at u6 u7 u8 u9 u10 utop
  obtain ⟨q6, q7, q8, q9, q10, qlo⟩ := returned_regs st cf hsize
  have keep := U.other
  refine ⟨⟨U.err, ?_, fun k => ?_⟩, code, U.pc.trans lk, aligned_sub s I.spAligned t 3 (by rw [U.sp]; rfl), ?_, ⟨arena, o, Fr, fun u m1 m2 m3 m4 => ?_⟩,
    by rw [U.mem]; exact C, hz, rfl, hcr, back⟩
  · rw [keep xCu (by decide), rel.2.1]
    exact cu_refund_step st.vm.cu 0
  · have cases11 : k.val < 6 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by revert k; decide
    rcases cases11 with h | rfl | rfl | rfl | rfl | rfl
    · have key : ∀ k : Fin 11, k.val < 6 → Arm64IsaLemmas.sbpfGpr k.val ∉ ([31#5, xCallDepth, Arm64IsaLemmas.sbpfGpr 6, Arm64IsaLemmas.sbpfGpr 7, Arm64IsaLemmas.sbpfGpr 8,
          Arm64IsaLemmas.sbpfGpr 9, Arm64IsaLemmas.sbpfGpr 10, xFrameTop] : List (BitVec 5)) := by decide
      exact (keep _ (key k h)).trans ((rel.2.2 k).trans (by rw [qlo k h]))
    · exact u6.trans (Fs.r6.trans (by show _ = (VmState.getReg (returned st cf).vm 6).toBitVec; rw [q6]))
    · exact u7.trans (Fs.r7.trans (by show _ = (VmState.getReg (returned st cf).vm 7).toBitVec; rw [q7]))
    · exact u8.trans (Fs.r8.trans (by show _ = (VmState.getReg (returned st cf).vm 8).toBitVec; rw [q8]))
    · exact u9.trans (Fs.r9.trans (by show _ = (VmState.getReg (returned st cf).vm 9).toBitVec; rw [q9]))
    · exact u10.trans (Fs.r10.trans (by show _ = (VmState.getReg (returned st cf).vm 10).toBitVec; rw [q10]))
  · rw [rdm, U.sp, spF, BitVec.add_assoc]; exact sl
  · rw [hcalls]
    refine memInv_pop I (n := n') hn (m1.trans U.mem) rfl rfl ((m4 _ (by simp)).trans (keep _ (by decide))) ((m4 _ (by simp)).trans (keep _ (by decide))) ?_ ?_ ?_ ?_
    · rw [m2, U.sp, e1, BitVec.add_assoc]; rfl
    · rw [m4 _ (by simp), U.dep]
    · rw [m4 _ (by simp), utop, q10]; exact Fs.top
    · rw [m3, rdm, U.sp, spF, e2, BitVec.add_assoc]; rfl

/-- **`exit` in the outermost activation** ends at the C caller, and memory outside the context is as the guest left it. -/
theorem At.exit_ends (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : ir.getSlot u.pc = .exit)
    (hz : st.vm.frames.size = 0) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧ ∃ k t', StepN (oracleMachine H) k (s, g) (t', g) ∧
      Observed env.ctx sp ra .ok { st.vm with cu := st.vm.cu - 1 } t' ∧ Arm64FaultPath.EndKept env.ctx s.mem t' := by
  obtain ⟨-, hn⟩ := A.last X (by rw [hop]; rfl)
  subst hn
  have H' := A.blk.here X.cov.fits A.inS A.one
  have rel := A.live.rel
  have ext := H'.ext
  have hcu := A.funded (by rw [hop]; exact Nat.le_refl 1)
  have hop' : ir.getSlot st.vm.pc = .exit := by rw [A.pc]; exact hop
  rw [hop] at rel ext
  rw [← A.pc] at ext
  obtain ⟨_, _, I, _⟩ := A.live.inv
  have R := X.cov.reloc
  obtain ⟨bOk, w1, z1, x1⟩ := X.cov.fits.epilogue.1.word X.cov.fits
  obtain ⟨bCom, E⟩ := X.epilogue
  have hz' := emitOpToBuf_size u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit
  have hm := mov_le (UInt64.ofNat st.vm.pc)
  have hW : measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit =
      (if plan.hasInternalCalls then 2 else 0) + measureMovImm64Words (UInt64.ofNat st.vm.pc) + 2 := rfl
  have hW' : measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit ≤ 8 := by
    rw [hW]; split <;> omega
  have hW1 : 2 ≤ measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit := by rw [hW]; omega
  have Lok : Link (fin ir plan).1 (fin ir plan).2 (fid plan 0) (word u) (measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit)
      (fidWord ir plan 0) 25 := by
    have ext' := ext
    rw [emitOpToBuf] at ext' hz'
    refine relocOk_link (op := encodeB 0#26) (kind := fixupB26)
      (q := word u + measureOpWords (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit - 1) R ext' rfl ?_ (by omega) (by omega) (by unfold slack; omega)
    dsimp only at hz'
    rw [emitBToTarget_size, H'.size] at hz'
    dsimp only
    omega
  have Lc : Link (fin ir plan).1 (fin ir plan).2 (fid plan 14) (fidWord ir plan 0) 3 (fidWord ir plan 14) 25 := by
    have x1' := x1
    unfold emitEpEntry at x1'
    refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan 0 + 2) R x1' rfl ?_ (by omega) (by omega) (by decide)
    simp only [emitArm64Word_size, z1]; omega
  obtain ⟨hs, k, t', hk, hh, kept⟩ := Arm64Call.exit_ends (sys := sys) hop' hcu (A.num X) A.live.cold rel A.blk.wf H'.size ext A.live.at'
    hz (fun hcalls => by rw [I.inv.depth hcalls, hz]) Lok w1 z1 x1 Lc E A.live.ctx A.live.fp A.live.caller
  exact ⟨hs, k, t', stepN_oracle H g hk, .of_haltRel hh, kept⟩

/-- **`exit`** returns to the C caller from the outermost activation, and behind the call otherwise. -/
theorem At.exit (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hop : ir.getSlot u.pc = .exit) {next j : Nat} :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) next j := by
  obtain ⟨-, hn⟩ := A.last X (by rw [hop]; rfl)
  subst hn
  have H' := A.blk.here X.cov.fits A.inS A.one
  have rel := A.live.rel
  have ext := H'.ext
  have hcu := A.funded (by rw [hop]; exact Nat.le_refl 1)
  have hop' : ir.getSlot st.vm.pc = .exit := by rw [A.pc]; exact hop
  rw [hop] at rel ext
  rw [← A.pc] at ext
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  have R := X.cov.reloc
  by_cases hd : 0 < st.vm.frames.size
  · have hcalls : plan.hasInternalCalls = true := by
      cases h : plan.hasInternalCalls with
      | true => rfl
      | false => rw [F.leaf h] at hd; exact absurd hd (by decide)
    obtain ⟨bh, wh, ph, xh⟩ := (X.cov.fits.ret hcalls).word X.cov.fits
    obtain ⟨cfgS, -, hp⟩ := X.cov.plan_eq
    have gB : Grew (emitBToTarget (u.buf.emitArm64Word (encodeCbz64 xCallDepth 2#19)) (fid plan 11))
        (emitOpToBuf u.buf (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) st.vm.pc .exit) := by
      unfold emitOpToBuf
      dsimp only
      rw [ite_eq_left (show (slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1).hasInternalCalls = true from hcalls)]
      show Grew _ (emitBToTarget ((emitMovImm64ToBuf (emitBToTarget (u.buf.emitArm64Word (encodeCbz64 xCallDepth 2#19)) (fid plan 11)) xTmp1 _).emitArm64Word _) _)
      infer_instance
    have xB := (gB.ext (Nat.lt_of_le_of_lt ext.bytesPrefix.1 X.cov.fits.code)).trans ext
    have Lh : Link (fin ir plan).1 (fin ir plan).2 (fid plan 11) (word u + 1) 1 (fidWord ir plan 11) 25 :=
      relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := word u + 1) R xB rfl (by rw [emitArm64Word_size, H'.size]; omega) (Nat.le_refl _) (by omega) (by decide)
    rw [hcalls] at I
    have size' : 11 ≤ (returned st st.vm.frames.back!).vm.regs.size := by
      show 11 ≤ (VmState.setReg _ _ _).regs.size
      simp only [VmState.setReg, Array.size_set!]
      exact A.live.size
    have B := F.last hd
    cases ho : o (st.vm.frames.size - 1) with
    | true =>
      rw [ho] at B
      obtain ⟨hcr, back⟩ : _ ∧ _ := B
      have hg := guest_exit (sys := sys) hop' hcu (A.num X) A.live.cold
      rw [ite_eq_left hd] at hg
      obtain ⟨k, t', hk, U⟩ := exit_unwinds (n := 0) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) hcalls rel A.blk.wf H'.size ext A.live.at' I hd Lh wh ph xh
      rw [hop]
      exact .resume (c := 1) (by rw [hop']; rfl) (.inl ⟨hg, rfl⟩) (stepN_oracle H g hk) (extMemLayoutEq_refl _) (resumed_of I F hcalls hcr hd ho back A.live.caller size' rel (loadedArm64_of_program_eq A.live.at'.1 U.program) U A.live.size)
    | false =>
    rw [ho] at B
    obtain ⟨i', S⟩ : ∃ i, RetSite ir plan _ i := B
    obtain ⟨b', w', z', x'⟩ := S.pop
    obtain ⟨hg, k, t', hk, hb, ha, I', hm⟩ := return_slot (sys := sys) (n := 0) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1)
      hop' hcalls A.live.size hcu (A.num X) A.live.cold rel A.blk.wf H'.size ext A.live.at' I hd Lh wh ph xh ho (S.addr hp X.cov.wf.numSlots_lt base)
      (fetch_emitted_word w' (by omega) x' A.live.at'.1)
    refine .back (c := 1) (st' := returned st st.vm.frames.back!) (by rw [hop']; rfl) (.inl ⟨hg, rfl⟩) (stepN_oracle H g hk) (extMemLayoutEq_refl _) (by rw [hop']; rfl) (i := i') S ?_
    rw [hop]
    refine ⟨hb, by rw [show behind ir plan i' - 1 + 1 = behind ir plan i' by omega] at ha; exact ha, ⟨arena, o, by rw [hcalls]; exact I', F.pop⟩, by rw [hm]; exact A.live.caller, size', rfl⟩
  have hz : st.vm.frames.size = 0 := by omega
  obtain ⟨hs, k, t', hk, ho, -⟩ := A.exit_ends X g hop hz
  exact .halt hs hk ho

/-- **One slot of a covered block** that asks nothing of the host's syscalls. -/
theorem At.step (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) (hok : SlotOk ir.cfg.stackFrameSize (ir.getSlot u.pc))
    (hns : ∀ h, ir.getSlot u.pc ≠ .callSyscall h) (hcr : ∀ r, ir.getSlot u.pc = .callReg r → CallxLive ir plan) (P : HasFrames ir → FramePos ir.cfg.stackFrameSize st)
    (Pc : HasFrames ir → ∀ f, stepPackedIr ir sys st = .cont (called ir st f) → FramePos ir.cfg.stackFrameSize (called ir st f)) :
    StepRes ir plan H base sp ra fb st g s (n + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
  rcases hok with h | h | h | h | h | h | ⟨tgt, h⟩ | ⟨hash, h⟩ | h | ⟨reg, h⟩ | h | h | h | ⟨d, h⟩
  · exact A.alu X g h
  · exact A.div X g h
  · exact A.branch X g h
  · exact A.mem X g h
  · exact A.exit X g h
  · refine A.invalid X g (fun tr mc? => by simp only [h]; rfl) (by simp only [h]; rfl) (by simp only [h]; rfl) (by simp only [h]; rfl) ?_
    exact (stepPackedIr_hot (op := .empty) (A.funded (by simp only [h]; exact Nat.le_refl 1)) (A.num X) A.live.cold (by simp only [A.pc]; exact h)).trans rfl
  · exact A.call X g h P Pc
  · exact absurd h (hns hash)
  · exact A.frame X g h (P ⟨u.pc, by rw [← A.pc]; exact A.num X, h⟩)
  · exact A.callReg X g (hcr reg h) h
  · exact A.macro X g h
  · exact A.condMacro X g h
  · exact A.wideMacro X g h
  · exact A.bump X g h

/-! ### Syscalls -/

theorem Observed.of_haltWord {ctx : BitVec 64} {ec : BitVec 32} {code : ExitCode} {vm : VmState} (h : HaltWord ctx sp ra ec vm s) (h0 : ec ≠ 0)
    (hc : code ≠ .syscallAbort → haltRel ctx sp ra code vm s) : Observed ctx sp ra code vm s := by
  by_cases e : code = .syscallAbort
  · obtain ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := h
    exact ⟨h1, h2, h3, fun h => absurd e h, fun _ => by rw [h6]; exact h0, h5, h7, fun h => by rw [h] at e; cases e⟩
  · exact .of_haltRel (hc e)

/-- **A syscall.** The host's side of the state is the guest's return data, before and behind it. -/
theorem At.syscall (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {hash : UInt32} (hop : ir.getSlot u.pc = .callSyscall hash) :
    (∃ st' k t', Took ir sys 1 st st' ∧ StepN (oracleMachine H) k (s, .of st.vm) (t', .of st'.vm) ∧ st'.vm.pc = st.vm.pc + 1 ∧
      (st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) ∧ Live ir plan env base sp ra fb st' 0 (behind ir plan i) t') ∨
    ∃ code vm k t' g', stepPackedIr ir sys st = .halt code vm ∧ code ≠ .ok ∧ StepN (oracleMachine H) k (s, .of st.vm) (t', g') ∧ Observed env.ctx sp ra code vm t' := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu ∧ (ir.getSlot u.pc).isBlockTerminator = true := by
    rw [hop]; exact ⟨rfl, rfl, rfl⟩
  have hcu := A.funded (by omega)
  have hpc := A.num X
  have hop' : ir.getSlot st.vm.pc = .callSyscall hash := by rw [A.pc]; exact hop
  obtain ⟨hend, h0⟩ := A.last X hc.2.2
  subst h0
  have ext := H'.ext
  rw [hop, ← A.pc] at ext
  have rel := A.live.rel
  rw [hc.1] at rel
  obtain ⟨arena, o, I, F⟩ := A.live.inv
  have help : ∀ s' : ArmState, CodeBuf.LoadedArm64 s' base (image ir plan) → HasWords base (fidWord ir plan 10) s' (syscallWords ir.version (fixedFrame4K ir.version plan.cfg)) := fun s' hl => by
    have h := X.cov.fits.syscallHelper (base := base) (by rw [(vers X).2]; exact X.cov.wf.noGaps) (X.cov.syscalls hpc hop') hl
    rw [(vers X).1] at h; exact h
  have hf : slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot u.pc) = [(.sysAbort, .syscallAbort, faultKindNone, 0)] := by rw [hop]; rfl
  have O := syscall_slot_linked (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc H hop' X.sysWf A.live.size hcu hpc
    A.live.cold rel A.blk.wf H'.size ext A.live.at' (by rw [← (vers X).1]; rw [← (vers X).1] at help; exact help) I
  have hbe := A.behind_eq X (by rw [hop]; exact ⟨rfl, rfl⟩) hc.2.2
  rw [H'.next, hop, ← A.pc] at hbe
  have hn := X.cov.bounds A.blk.lt
  have hn' := X.cov.wf.numSlots_lt
  cases ho : sys hash (syscallVm st) with
  | cont vm' =>
    unfold SyscallOutcome at O
    rw [ho] at O
    obtain ⟨hg, hp', -, k, t', L, hk, hb, ha, -, I', hfr, above⟩ := O
    refine .inl ⟨_, k, t', .inl ⟨hg, rfl⟩, hk, hp', (X.sysWf.stack ho).2, hb, by rw [hbe]; exact ha, ⟨_, o, I', ?_⟩, Caller.congr A.live.caller (fun x h1 h2 => above x (by omega) ?_), ?_, rfl⟩
    · show FramesOk ir plan o vm'.frames
      rw [hfr]; exact F
    · have := X.room; omega
    · exact (X.sysWf.pcWf _ (syscallVm st) _ A.live.size ho).1
  | halt code vm' =>
    obtain ⟨b, E⟩ := X.epilogue
    have S := X.cov.fits.fault_here X.cov.reloc X.img X.wf (A.stub1 X hf hc.2.1) (Nat.zero_lt_succ _)
    have aux : (auxOf faultKindNone 0).toBitVec = 0#8 := by decide
    rw [aux] at S
    have S : StubHere base (fin ir plan).1 (fin ir plan).2 env (wordOf (fin ir plan).2 (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1.sysAbort) (fidWord ir plan 14)
      st.vm.pc 0 .syscallAbort 0#8 := by rw [A.pc]; exact S
    obtain ⟨hg, k, t', g', ec, hk, hw, h0, hh⟩ := syscall_ends H O ho E S X.wf (by omega) X.room A.live.caller
    -- An abort stub preserves the nonzero callback status. An ok return would require zero.
    have obs := Observed.of_haltWord hw h0 hh
    have ne : code ≠ .ok := Arm64IsaAuditSound.status_ne_ok h0 fun h =>
      hw.2.2.2.2.1.symm.trans (obs.exit h)
    exact .inr ⟨code, _, k, t', g', hg, ne, hk, obs⟩

end Slot

end

#trjitt_verify_axioms InBlock.here
#trjitt_verify_axioms At.exit_ends
#trjitt_verify_axioms InBlock.next
#trjitt_verify_axioms At.step
#trjitt_verify_axioms At.held
#trjitt_verify_axioms At.syscall

end Trjitt.Backend.Arm64ProgramSim
