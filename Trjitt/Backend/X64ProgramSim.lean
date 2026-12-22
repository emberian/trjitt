import Trjitt.Backend.X64BlockEntry
import Trjitt.Backend.X64EntryLive
import Trjitt.Backend.X64WholeSim

/-!
# Whole programs of covered blocks on x86-64

`coveredSim`: a `PackedSegmentSimSpec` for the image `compileX64` writes, over the host machine with its
syscall and store-fault callbacks, from the C call to the return to the C caller. It holds for `Covered`
programs. A block is covered when it is one plain slice of slots `slot_step` proves (every arithmetic and
memory operation, every branch) or `exit`, clears no vector state and is no loop superblock.

What a block does when the guest cannot pay for it is the parameter `Broke`. `broke_pure` supplies it for
blocks without memory accesses, `broke_unit` for blocks of cost one; a proof of the shared cold stepper
supplies it for every block.

Each guest step is matched on its own: the host stands at a block's label, in front of a slot, or, once the
guest cannot pay, at the label until the guest halts (`At`).
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ProgramSim

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.MachPlanSliceProofs

/-! ## 1. Covered programs -/

/-- A slot this file simulates. -/
def SlotOk (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) : Prop :=
  BlockOp fast F xmm pc op ∨ op = .exit

abbrev slotFrag (fast : Bool) (F : Nat) : Frag := fun _ env pc op => SlotOk fast F env.xmm pc op

theorem slotFrag_emitted {fast : Bool} {F : Nat} {ir : PackedIrProg} {env : SliceEnv} (hslow : env.forceSlowWin = false) :
    EmittedByOp (slotFrag fast F) ir env := by
  intro s pc cu hlt h
  rcases h with h | h
  · exact sliceOp_block s hlt hslow h
  · rcases s with ⟨tk, b⟩
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow]
    generalize ir.getSlot pc = op at h
    subst h
    rfl

theorem SlotOk.meta {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView}
    (h : SlotOk fast F xmm pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ op.maxCu ≤ op.slotSpan := by
  rcases h with h | rfl
  · exact h.meta
  · exact ⟨rfl, by decide, by decide⟩

/-- Some block starts at `pc`. -/
def IsStart (plan : MachPlan) (pc : Nat) : Prop :=
  ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc

/-- **A covered block.** -/
structure BlockOk (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Prop where
  /-- It keeps no window in a vector register across its entry. -/
  clear   : clearAt ir (drvInp plan) i = 0
  /-- It is not emitted as a loop superblock. -/
  loop    : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
    (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = none
  /-- It is one plain slice. -/
  plain   : ((drvInp plan).block i).slices.isEmpty = true
  strides : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat
  slots   : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
    SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q (ir.getSlot q)
  /-- Its branches lead to blocks. -/
  jumps   : ∀ q tgt, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
    BranchTo q tgt (ir.getSlot q) → IsStart plan tgt
  /-- So does falling off its end. -/
  next    : blockEndsUnconditional ir ((drvInp plan).block i) = false → IsStart plan plan.blocks[i]!.endPc.toNat

/-- **A covered program**, compiled for its canonical plan. -/
structure Covered (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Prop where
  wf     : TargetIrWf ir
  canon  : ∃ cfgS : CfgSummary, plan = buildMachPlan ir cfgS
  fits   : DriverFits ir plan
  /-- No internal calls: `exit` always returns to the C caller. -/
  leaf   : plan.hasInternalCalls = false
  blocks : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i
  entry  : IsStart plan ir.entryPc

/-! ## 2. Where the host stands -/

section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- Covered programs have no internal calls, so no address is a return address. -/
abbrev noRet : Nat → Addr → Prop := fun _ _ => False
abbrev noThunk : CallKind → Addr → Prop := fun _ _ => False

/-- The joint state between slots, at image offset `off` with `n` units of the debit outstanding, for a
    program entered on `vmE`. -/
abbrev LiveAt (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (off : Nat)
    (st : PackedIrState) (n : Nat) (s : State) : Prop :=
  Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE
    (x64FrameBias ir plan.cfg) noRet noThunk off st n s

/-- The same with the guest at `pc` and the outstanding debit funded, as the slot theorems take it. -/
abbrev Cur (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (off n pc : Nat) (st : PackedIrState) (s : State) : Prop :=
  Cursor ir.version ir.cfg arch.profile.feat (oracleEnv a)
    (a.site vmE (x64FrameBias ir plan.cfg) noRet noThunk) (entryTop a) fast ir.cfg.stackFrameSize
    (compileX64 ir plan).code off n pc st s

/-- **At the label of block `i`** with no debit outstanding. -/
structure AtBlock (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState)
    (i : Nat) (st : PackedIrState) (s : State) : Prop where
  lt     : i < plan.blocks.size
  pc     : st.vm.pc = plan.blocks[i]!.startPc.toNat
  cold   : st.coldMidBlock = false
  frames : st.vm.frames = #[]
  frame  : fast = true → FramePos ir.cfg.stackFrameSize st
  live   : LiveAt arch a ir plan vmE (finalAt ir plan
             plan.blocks[i]!.startPc.toNat) st 0 s

/-- The guest halts with `code` in `vm`, some steps from here. -/
inductive Fated (ir : PackedIrProg) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) : PackedIrState → Prop
  | now {st : PackedIrState} (h : stepPackedIr ir sys st = .halt code vm) : Fated ir sys code vm st
  | later {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') (h' : Fated ir sys code vm st') :
      Fated ir sys code vm st

theorem Fated.of_doomed {st : PackedIrState} {vm : VmState} (h : Doomed ir sys st vm) :
    Fated ir sys .outOfCompute vm st := by
  induction h with
  | now h => exact .now h
  | later h _ ih => exact .later (.inl ⟨h, rfl⟩) ih

/-- **What an underfunded entry into block `i` does**: the guest halts somewhere in the block, out of compute
    or at a trap in front of that, and the host reports the same halt to the C caller. -/
def Broke (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) : Prop :=
  ∀ (vmE : VmState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide),
    AtBlock arch a ir plan fast vmE i st m.1.1 →
    st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat →
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧
      Observed a code vm t.1.1

/-- **The simulation relation.** -/
inductive At (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  /-- The C caller has just called the image. -/
  | start (vm : VmState) (hst : st = { vm := vm }) (he : EntryState ir vm) (hr : R10InStackBand vm)
      (hF : fast = true → FramePos ir.cfg.stackFrameSize { vm := vm })
      (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
  | block (vmE : VmState) (i : Nat) (h : AtBlock arch a ir plan fast vmE i st m.1.1)
  /-- In front of a slot, with `cu` units of the block's debit used. -/
  | slot (vmE : VmState) (i : Nat) (hi : i < plan.blocks.size) (s e : EmitState) (pc cu len : Nat)
      (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
      (hs : Slots ir (hotPlan (drvInp plan))
        ((drvInp plan).block i).blockMaxCu.toNat false false
        (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
          SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op)
        s pc cu e ((drvInp plan).block i).endPc.toNat
        ((drvInp plan).block i).blockMaxCu.toNat (len + 1))
      (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
      (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc)
      (hf : st.vm.frames = #[])
      (C : Cur arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1
        (compileX64CodeBuf ir plan).2 s.cb.bytes.size)
        (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1)
  /-- The guest cannot pay: the host waits for its halt. -/
  | broke (code : ExitCode) (vm : VmState) (hd : Fated ir sys code vm st) (k : Nat) (t : X64Arch.MachineState × HostSide) (hk : 1 ≤ k)
      (run : StepN (arch.oracleMachine H) k m t) (ho : Observed a code vm t.1.1)

/-- One guest step matched by the host. -/
def Moves (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Took ir sys c st st' ∧
    StepN (arch.oracleMachine H) k m m' ∧ At arch a ir plan fast H st' m') ∨
  (∃ (code : ExitCode) (vm' : VmState) (k : Nat) (m' : X64Arch.MachineState × HostSide),
    stepPackedIr ir sys st = .halt code vm' ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧ Observed a code vm' m'.1.1)

theorem Moves.trans {st : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k : Nat}
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast H st m1) :
    Moves arch a ir plan fast H st m := by
  rcases h1 with ⟨c, st', k', m', h2, h3, h4⟩ | ⟨code, vm', k', m', h2, h3, h4, h5⟩
  · exact .inl ⟨c, st', _, m', h2, h.trans h3, h4⟩
  · exact .inr ⟨code, vm', _, m', h2, by omega, h.trans h4, h5⟩

/-- A guest about to halt and its waiting host. -/
theorem broke_moves {st : PackedIrState} {m t : X64Arch.MachineState × HostSide} {code : ExitCode} {vm : VmState} {k : Nat}
    (hd : Fated ir sys code vm st) (hk : 1 ≤ k) (run : StepN (arch.oracleMachine H) k m t)
    (ho : Observed a code vm t.1.1) : Moves arch a ir plan fast H st m := by
  cases hd with
  | now h => exact .inr ⟨_, _, k, t, h, hk, run, ho⟩
  | later h h' => exact .inl ⟨_, _, 0, m, h, .zero _, .broke code vm h' k t hk run ho⟩

/-- A state between slots is not back in the C caller. -/
theorem live_not_halted (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) {vmE vm : VmState} {off n : Nat} {st : PackedIrState}
    {code : ExitCode} {s : State} (h : LiveAt arch a ir plan vmE off st n s) : ¬ HaltRel a code vm s := by
  intro hh
  obtain ⟨p, h1, h2, -⟩ := (h.between hwf).sp hwf hroom
  have h3 := hh.rsp
  rw [h1] at h3
  have hs := hwf.stack_lt
  have e := congrArg BitVec.toNat h3
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

/-! ## 3. A slot -/

/-- The program-wide facts of a run. -/
structure Setting (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop where
  cov    : Covered ir plan fast
  serves : X64StoreFault.ServesFaults H
  abi    : AbiWf a
  room   : StackRoom a ir.cfg
  img    : (compileX64 ir plan).code.size ≤ a.codeLen

theorem Setting.planWf (X : Setting arch a ir plan fast H) : MachPlanWf ir plan := by
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  exact buildMachPlan_wf ir cfgS X.cov.wf.toPackedIrWf X.cov.wf.numSlots_lt

theorem Setting.starts (X : Setting arch a ir plan fast H) : StartsWf ir (drvInp plan) := by
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  exact planned_starts ir cfgS X.cov.wf.toPackedIrWf X.cov.wf.numSlots_lt

theorem Setting.image (X : Setting arch a ir plan fast H) :
    ImageOk arch H ir.cfg (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan))
      (fixedIds ir (drvInp plan)) (dynEnd ir plan) :=
  X64CompiledHelpers.compiled_imageOk (env := oracleEnv a) X.cov.fits X.serves X.planWf.cfg_eq X.cov.wf.noGaps X.img
    (dynEnd_le X.cov.fits)

theorem Setting.ctx (X : Setting arch a ir plan fast H) (vmE : VmState) {i : Nat}
    (hb : ((drvInp plan).block i).blockMaxCu.toNat ≤ ir.numSlots) :
    BlockCtx ir.version ir (a.site vmE (x64FrameBias ir plan.cfg) noRet noThunk)
      (drvTargets ir (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat where
  wf := X.cov.wf.operands
  gaps := X.cov.wf.noGaps
  ver := rfl
  bias := rfl
  le := x64FrameBias_bound _ _
  bmax := by have := X.cov.wf.slots_lt; omega

/-- Block `i` in both numberings. -/
theorem Setting.start_eq (_ : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    plan.blocks[i]!.startPc = ((drvInp plan).block i).startPc ∧ plan.blocks[i]!.endPc = ((drvInp plan).block i).endPc ∧
    plan.blocks[i]!.blockMaxCu = ((drvInp plan).block i).blockMaxCu := by
  rw [ofPlan_block plan i hi]; exact ⟨rfl, rfl, rfl⟩

/-- The slots of block `i`, behind its debit. -/
theorem Setting.layout (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) :
    ∃ (j : Nat) (e : EmitState) (len : Nat), j < plan.coldOocDescs.size ∧ 0 < len ∧
      Slots ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false
        (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
          SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op)
        (blockDebit ir plan i (oocId ir (drvInp plan) j)) ((drvInp plan).block i).startPc.toNat 0 e
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat len ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e ∧
      ((drvInp plan).block i).blockMaxCu.toNat ≤ ir.numSlots := by
  have B := X.cov.blocks i hi
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  obtain ⟨j, e, len, hj, -, h1, h2, h3, h4⟩ := planned_layout (G := slotFrag fast ir.cfg.stackFrameSize) cfgS
    X.cov.wf.toPackedIrWf X.cov.fits hi (slotFrag_emitted rfl) (fun _ _ h => SlotOk.meta h) B.clear B.loop B.plain
    B.strides B.slots
  exact ⟨j, e, len, hj, h1, h2, h3, h4⟩

/-- A covered operation leaves the call stack alone. -/
theorem took_frames {st st' : PackedIrState} {c F : Nat} {xmm : X64Xmm.Plan} (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hop : BlockOp fast F xmm st.vm.pc (ir.getSlot st.vm.pc))
    (h : Took ir sys c st st') : st'.vm.frames = st.vm.frames := by
  have key := stepOpView_nonCall_preserves_frames_and_cold ir sys (ir.getSlot st.vm.pc)
    (st := { st with coldMidBlock := false }) (st' := st') rfl
  have hn : (∀ tgt, ir.getSlot st.vm.pc ≠ .callImm tgt) ∧ (∀ h, ir.getSlot st.vm.pc ≠ .callSyscall h) ∧
      (∀ r, ir.getSlot st.vm.pc ≠ .callReg r) ∧ ir.getSlot st.vm.pc ≠ .exit := by
    revert hop
    generalize ir.getSlot st.vm.pc = op
    intro hop
    cases hop with
    | run h _ =>
      cases h with
      | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
      | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
      | _ => exact ⟨by simp, by simp, by simp, by simp⟩
    | jcc h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | fused => exact ⟨by simp, by simp, by simp, by simp⟩
    | ja => exact ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨k1, k2⟩ := key hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  have hs := Arm64SliceSim.stepPackedIr_hot (sys := sys) hcu hpc hcold rfl
  rcases h with ⟨h, -⟩ | ⟨short, h, -⟩
  · rw [hs] at h; exact (k1 h).2
  · rw [hs] at h; exact (k2 _ _ h).2

/-- A cursor at the label of a block's start is `AtBlock`. -/
theorem atBlock_of_cursor {vmE : VmState} {st : PackedIrState} {s : State} {tgt : Nat}
    (hS : IsStart plan tgt) (hn : tgt < ir.numSlots) (hf : st.vm.frames = #[])
    (C : Cur arch a ir plan fast vmE (finalAt ir plan (jumpId ir tgt)) 0 tgt st s) :
    ∃ i, AtBlock arch a ir plan fast vmE i st s := by
  obtain ⟨i, hi, hs⟩ := hS
  have e : jumpId ir tgt = tgt := by unfold jumpId; exact ite_eq_left hn
  rw [e] at C
  exact ⟨i, hi, by rw [hs]; exact C.pc, C.cold, hf, C.inv.frame, by rw [hs]; exact ⟨C.rel, C.at_, C.inv.mem⟩⟩

theorem start_lt (X : Setting arch a ir plan fast H) {tgt : Nat} (hS : IsStart plan tgt) :
    tgt < ir.numSlots := by
  obtain ⟨i, hi, hs⟩ := hS
  have := X.planWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi, hs] at this
  omega

/-- The host halts from a live state in at least one step. -/
theorem halts_of_run (X : Setting arch a ir plan fast H) {vmE vm : VmState} {off n k : Nat} {st : PackedIrState}
    {code : ExitCode} {m m' : X64Arch.MachineState × HostSide} (hstep : stepPackedIr ir sys st = .halt code vm)
    (hL : LiveAt arch a ir plan vmE off st n m.1.1) (run : StepN (arch.oracleMachine H) k m m')
    (hh : HaltRel a code vm m'.1.1) : Moves arch a ir plan fast H st m := by
  refine .inr ⟨code, vm, k, m', hstep, ?_, run, .of_haltRel hh⟩
  cases run with
  | zero => exact absurd hh (live_not_halted X.abi X.room hL)
  | succ _ _ => omega

/-- **`exit`**: back to the C caller with `ok`. -/
theorem exit_moves (X : Setting arch a ir plan fast H) {vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} {s : EmitState} {bmax cu : Nat}
    (hop : ir.getSlot st.vm.pc = .exit) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hf : st.vm.frames = #[]) (hlt : cu + 1 ≤ bmax) (hb : bmax < 2 ^ 31)
    (hT : s.targets = drvTargets ir (drvInp plan))
    (hw : CodeBufFixupsWf s.cb) (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax false false
      st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (hL : LiveAt arch a ir plan vmE (x64RemapOff (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 s.cb.bytes.size) st (bmax - cu) m.1.1) :
    Moves arch a ir plan fast H st m := by
  have h := X.cov.fits
  have h0 := fixedId_lt h (show 0 ≤ 18 by decide)
  have hrf : bmax - min bmax (cu + 1) = bmax - (cu + 1) := by omega
  have E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s).cb
      (exitTopItems st.vm.pc.toUInt32 (bmax - (cu + 1)) (ir.numSlots + 0).toUInt32) := by
    have e1 : (hotPlan (drvInp plan)).hasInternalCalls = false := X.cov.leaf
    unfold slotOut
    rw [hop]
    unfold emitX64Op
    dsimp only
    rw [e1]
    simp only [Bool.not_false, ↓reduceIte]
    rw [X64LayoutProofs.withCb_cb, hrf, hT]
    apply Emits.via
    unfold exitTopItems
    eitems
  have I := E.link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw ext
    (wf_compiled h) (fun opc t ht => by
      have e' : t = (ir.numSlots + 0).toUInt32 := by
        unfold exitTopItems optIns at ht
        split at ht <;>
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
            false_or, Item.rel.injEq] at ht <;> exact ht.2
      rw [e']; exact ⟨h0.2, (compiled_valid h _ h0.2).1⟩)
  have hB := hL.between X.abi
  rw [show bmax - cu = bmax - (cu + 1) + 1 by omega] at hB
  obtain ⟨p, p1, p2, x⟩ := Between.exitSite X.abi X.room X.img hB
  have z : RunIn arch.profile a (compileX64 ir plan).code 0 m.1.1 := ⟨X.abi, x.env, by omega⟩
  have hepi : land ir plan (ir.numSlots + 0).toUInt32 < (compileX64 ir plan).code.size := by
    rw [land_fixed h (by decide)]; exact (compiled_epilogue h).inside
  have run := exitTail_haltRel (pc32 := st.vm.pc.toUInt32) (F := []) X.abi z x (Nat.zero_le _) (by omega)
    (by show st.vm.pc = _; exact (toUInt32_toNat_of_lt (by have := X.cov.wf.numSlots_lt; omega)).symm)
    (CS.start (lo := 0) (c := false) z hL.2.1.1 (fun _ h => nomatch h)) (fun _ => rfl) rfl rfl I hepi (epilogueAt_compiled h)
  obtain ⟨j, t, ht, hh⟩ := of_execReach arch run m.1.2
  refine halts_of_run X ?_ hL (X64Arch.stepN_oracle_of_machine arch H m.2 ht) hh
  rw [Arm64SliceSim.stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hf]
  rfl

/-- The last slot of a block, met by the walk that decides whether the block ends in a transfer. -/
theorem go_last {ir : PackedIrProg} {e q : Nat} {fuel : Nat} :
    ∀ {s : Nat} (l : Nat), Strides ir s q → q < e → e ≤ q + (ir.getSlot q).slotSpan →
      (∀ p, Strides ir s p → p ≤ q → (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan) → e - s < fuel →
      blockEndsUnconditional.go ir e s l fuel = q := by
  induction fuel with
  | zero => intro s l _ _ _ _ h; omega
  | succ f ih =>
    intro s l hs hq he hm hf
    have hle := hs.le
    have hp := slotSpan_pos (ir.getSlot s)
    rw [blockEndsUnconditional.go]
    simp only [ge_iff_le, Nat.not_le.mpr (show s < e by omega), ↓reduceIte, opSlotAdvance_eq_slotSpan]
    cases hs with
    | refl =>
      cases f with
      | zero => omega
      | succ f =>
        rw [blockEndsUnconditional.go]
        simp only [ge_iff_le, he, ↓reduceIte]
    | step hr =>
      rw [hm s (.refl _) hle] at hr
      refine ih _ hr hq he (fun p hp' hpq => hm p (.step (by rw [hm s (.refl _) hle]; exact hp')) hpq) (by omega)

/-- **Behind the last slot of a block** that can fall through: on to the label of the block's end. -/
theorem last_moves (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi : i < plan.blocks.size) {e : EmitState} {pc : Nat}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc) (hqE : pc < ((drvInp plan).block i).endPc.toNat)
    (hend : ((drvInp plan).block i).endPc.toNat ≤ pc + (ir.getSlot pc).slotSpan) (hfalls : Falls (ir.getSlot pc))
    (hf : st.vm.frames = #[])
    (C : Cur arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      e.cb.bytes.size) 0 ((drvInp plan).block i).endPc.toNat st m.1.1) :
    ∃ (k : Nat) (m' : X64Arch.MachineState × HostSide) (j : Nat), StepN (arch.oracleMachine H) k m m' ∧
      AtBlock arch a ir plan fast vmE j st m'.1.1 := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have B := X.cov.blocks i hi
  have hall : ∀ p, Strides ir ((drvInp plan).block i).startPc.toNat p → p ≤ pc →
      (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan := fun p hp hle =>
    (SlotOk.meta (B.slots p (by rw [eS]; exact hp) (by rw [eE]; omega))).1
  have hfl : blockEndsUnconditional ir ((drvInp plan).block i) = false := by
    refine falls_not_unconditional ?_
    rw [go_last _ hd hqE hend hall (Nat.lt_succ_self _)]
    exact hfalls
  have hcl : nextPcAt (drvInp plan) i = some ((drvInp plan).block i).endPc.toNat → clearAt ir (drvInp plan) (i + 1) = 0 :=
    fun hn => by
      unfold nextPcAt at hn
      split at hn
      · rename_i hk
        exact (X.cov.blocks (i + 1) (by rw [← ofPlan_headers_size]; exact hk)).clear
      · cases hn
  obtain ⟨mu, k', s1, C2⟩ := tail_run X.cov.fits X.starts hi' hcl hfl w0 ht C
  have hS := B.next hfl
  rw [eE] at hS
  obtain ⟨j, A⟩ := atBlock_of_cursor hS (start_lt X hS) hf C2
  exact ⟨k', (mu, m.2), j, X64Arch.stepN_oracle_of_machine arch H m.2 s1, A⟩

/-- **In front of a slot**, the guest's step is matched: on to the next slot or block, to a branch target, or
    back to the C caller. -/
theorem slot_moves (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi : i < plan.blocks.size) {s e : EmitState} {pc cu len : Nat}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hs : Slots ir (hotPlan (drvInp plan))
      ((drvInp plan).block i).blockMaxCu.toNat false false
      (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
        SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op)
      s pc cu e ((drvInp plan).block i).endPc.toNat
      ((drvInp plan).block i).blockMaxCu.toNat (len + 1))
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat pc) (hf : st.vm.frames = #[])
    (hb : ((drvInp plan).block i).blockMaxCu.toNat ≤ ir.numSlots)
    (C : Cur arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 s.cb.bytes.size)
      (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1) :
    Moves arch a ir plan fast H st m := by
  have h := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have P := placed_block h X.starts hi'
  have wt : Walk (fixedIds ir (drvInp plan)) e
      (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockTail; infer_instance
  have B := X.cov.blocks i hi
  have hslots := X.cov.wf.slots_lt
  have hpc := C.pc
  cases hs with
  | cons hq hlt hr =>
    obtain ⟨hqE, hok⟩ := hq
    have hcle := hr.cu_le
    have h1 := (hr.walk (fixedIds ir (drvInp plan))).trans wt
    have hmc := SlotOk.meta hok
    have hmc1 : 1 ≤ opCuMax (ir.getSlot pc) := hmc.2.1
    have hfund := C.fund
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    rcases hok with hok | hexit
    · -- a covered operation
      have hop' : BlockOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) st.vm.pc
          (ir.getSlot st.vm.pc) := by rw [hpc]; exact hok
      have S := slot_step (g := m.2) (ms := m.1) (X.ctx vmE hb) X.image P w0 h1 hok hlt hcle C
      rcases S with ⟨c, st', mt, k, t1, t2, t3, C'⟩ | ⟨c, tgt, st', mt, k, t1, t2, t3, C'⟩ | hh
      · -- on to the slot behind it
        have hf' := (took_frames hcu (by rw [hpc]; exact hlt) C.cold hop' t1).trans hf
        have hd' : Strides ir ((drvInp plan).block i).startPc.toNat (pc + (ir.getSlot pc).slotSpan) := by
          rw [← hmc.1]; exact hd.trans (.step (.refl _))
        cases len with
        | succ len =>
          exact .inl ⟨c, st', k, (mt, m.2), t1, t2, .slot vmE i hi _ e _ _ len (w0.trans inferInstance) hr ht hd' hf' C'⟩
        | zero =>
          -- it was the last one
          have hrE : ∀ {s' : EmitState} {q c' : Nat}, Slots ir (hotPlan (drvInp plan))
              ((drvInp plan).block i).blockMaxCu.toNat false false
              (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
                SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op)
              s' q c' e ((drvInp plan).block i).endPc.toNat
              ((drvInp plan).block i).blockMaxCu.toNat 0 →
              s' = e ∧ q = ((drvInp plan).block i).endPc.toNat ∧
                c' = ((drvInp plan).block i).blockMaxCu.toNat := by
            intro s' q c' h; cases h; exact ⟨rfl, rfl, rfl⟩
          obtain ⟨r1, r2, r3⟩ := hrE hr
          have hend : ((drvInp plan).block i).endPc.toNat ≤ pc + (ir.getSlot pc).slotSpan := Nat.le_of_eq r2.symm
          rw [r1, r2, r3, Nat.sub_self] at C'
          have hwe : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e := by
            rw [← r1]; exact w0.trans inferInstance
          obtain ⟨k', m', j, s1, A⟩ := last_moves (m := (mt, m.2)) X hi hwe ht hd hqE hend t3 hf' C'
          exact .inl ⟨c, st', _, m', t1, t2.trans s1, .block vmE j A⟩
      · -- a taken branch
        have hf' := (took_frames hcu (by rw [hpc]; exact hlt) C.cold hop' t1).trans hf
        have hS := B.jumps pc tgt (by rw [eS]; exact hd) (by rw [eE]; exact hqE) t3
        rw [jumpId_eq h rfl] at C'
        obtain ⟨j, A⟩ := atBlock_of_cursor hS (start_lt X hS) hf' C'
        exact .inl ⟨c, st', k, (mt, m.2), t1, t2, .block vmE j A⟩
      · -- a trap
        obtain ⟨code, vm', mt, k, r1, r2, r3⟩ := runHalt_haltRel h X.abi X.room X.img (hot_tasks_exit ir _ hi') hh
        exact halts_of_run X r1 ⟨C.rel, C.at_, C.inv.mem⟩ r2 r3
    · -- `exit`
      have hc1 : opCuMax (ir.getSlot pc) = 1 := by rw [hexit]; rfl
      rw [hc1] at hcle
      subst hpc
      exact exit_moves X hexit hlt C.cold hcu hf hcle (by omega) (w0.targets.trans P.targets) (P.good_at w0 (Walk.trans (inferInstance : Walk _ s
        (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false st.vm.pc cu s)) h1)).wf
        (P.ext_at (w0.trans inferInstance) h1) ⟨C.rel, C.at_, C.inv.mem⟩

/-- **At a block's label.** -/
theorem block_moves (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {vmE : VmState} {i : Nat}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (A : AtBlock arch a ir plan fast vmE i st m.1.1) :
    Moves arch a ir plan fast H st m := by
  have h := X.cov.fits
  have hi := A.lt
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  by_cases hu : st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat
  · obtain ⟨_, vm, hd, k, t, hk, run, ho⟩ := hbroke i hi vmE st m A hu
    exact broke_moves hd hk run ho
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have B := X.cov.blocks i hi
  have hslots := X.cov.wf.slots_lt
  obtain ⟨j, e, len, hj, hl0, hsl, htail, hb⟩ := X.layout hi
  have wt : Walk (fixedIds ir (drvInp plan)) e
      (hot ir (drvInp plan) (i + 1)).1 := by rw [htail]; unfold blockTail; infer_instance
  have C : Cur arch a ir plan fast vmE (finalAt ir plan
      ((drvInp plan).block i).startPc.toNat) 0 ((drvInp plan).block i).startPc.toNat
      st m.1.1 := by
    rw [← eS]
    exact ⟨A.pc, A.cold, by omega, A.live.1, A.live.2.1, ⟨A.live.2.2, A.frame⟩⟩
  obtain ⟨m0, r0, -, hd⟩ := debit_run h X.starts hi' hj (by omega) ((hsl.walk _).trans wt) C
  rw [eC] at hu
  rcases hd with ⟨hu', -⟩ | C0
  · exact absurd hu' hu
  · obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
    exact Moves.trans (m1 := (m0, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r0)
      (slot_moves X hi inferInstance hsl htail (.refl _) A.frames hb C0)

/-! ## 4. The C call -/

/-- **From the C caller** to the entry block. -/
theorem start_moves (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {vm : VmState} (he : EntryState ir vm)
    (hr : R10InStackBand vm) (hF : fast = true → FramePos ir.cfg.stackFrameSize { vm := vm })
    {m : X64Arch.MachineState × HostSide} (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1) :
    Moves arch a ir plan fast H { vm := vm } m := by
  have h := X.cov.fits
  obtain ⟨i, hi, hs⟩ := X.cov.entry
  have hent : plan.entryPc.toNat = ir.entryPc := X.planWf.entryPc_eq
  have hlt := start_lt X X.cov.entry
  have hsz : 0 < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; omega
  have eA : entryAt ir plan = finalAt ir plan plan.blocks[i]!.startPc.toNat := by
    rw [entryAt_block h X.starts hsz (X.cov.blocks 0 (by omega)).clear (by rw [hent]; exact hlt), hent, hs]
  have hin : entryAt ir plan < (compileX64 ir plan).code.size := by
    rw [eA, (X.start_eq hi).1]
    exact (compiled_block h X.starts (by rw [ofPlan_headers_size]; exact hi)).inside
  obtain ⟨k, t, run, hL⟩ := of_execReach arch (compiled_entry_live (ret := noRet) (thunk := noThunk) h X.planWf.cfg_eq C
    (fun _ => hin) he.regsWf he.frames hr) m.1.2
  refine Moves.trans (m1 := (t, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 run) (block_moves X hbroke (vmE := vm)
    ⟨hi, ?_, rfl, he.frames, hF, by rw [← eA]; exact hL⟩)
  show vm.pc = _
  rw [he.pc, hs]

/-- Every state of the relation has a match for the guest's next step. -/
theorem at_moves (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : At arch a ir plan fast H st m) : Moves arch a ir plan fast H st m := by
  cases h with
  | start vm hst he hr hF C => subst hst; exact start_moves X hbroke he hr hF C
  | block vmE i h => exact block_moves X hbroke h
  | slot vmE i hi s e pc cu len w0 hs ht hd hf C =>
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := X.layout hi
    exact slot_moves X hi w0 hs ht hd hf hb C
  | broke code vm hd k t hk run ho => exact broke_moves hd hk run ho

/-! ## 5. The simulation -/

theorem path_refl {st0 st : PackedIrState} (h : PackedUnitPath packedSemantics ir sys (fun _ => true) st0 st) : st = st0 := by
  cases h with
  | refl => rfl
  | snoc _ h _ => cases h

/-- **The compiled image simulates a covered program**, from the C call on. `Broke` is what is left of a
    block the guest cannot pay for. -/
def coveredSim (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) :
    PackedSegmentSimSpec (arch.oracleMachine H) packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := At arch a ir plan fast H
  haltRel := fun code vm m => Observed a code vm m.1.1
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases at_moves X hbroke h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rw [hs] at hh; cases hh
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases at_moves X hbroke h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rw [hs] at hh; cases hh
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases at_moves X hbroke h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rw [hs] at hh; cases hh; exact ⟨k, m', hk, run, ho⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases at_moves X hbroke h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rw [hs] at hh; cases hh

/-- **Whole runs.** A C call of a covered program's image returns with the exit code, meter, halt pc and result
    of the guest's run, unless the guest's own fuel ran out first. -/
theorem covered_whole_run (X : Setting arch a ir plan fast H)
    (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : X64Arch.MachineState × HostSide} (he : EntryState ir vm) (hr : R10InStackBand vm)
    (hF : fast = true → FramePos ir.cfg.stackFrameSize { vm := vm })
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      Observed a code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  packedSegmentSim_whole_run (coveredSim X hbroke) fuel vm m (At.start vm rfl he hr hF C) hrun

/-! ## 6. Blocks the guest cannot pay for -/

theorem AtBlock.between (hwf : AbiWf a) {vmE : VmState} {i : Nat} {st : PackedIrState} {s : State}
    (A : AtBlock arch a ir plan fast vmE i st s) :
    Between arch.profile a (compileX64 ir plan).code ir.version ir.cfg st.vm (x64FrameBias ir plan.cfg) noRet noThunk
      (finalAt ir plan plan.blocks[i]!.startPc.toNat) st 0 s := A.live.between hwf

/-- **A block of cost one**: the guest is out of compute where it stands. -/
theorem broke_unit (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (h1 : plan.blocks[i]!.blockMaxCu.toNat = 1) : Broke arch a ir plan fast H i := by
  intro vmE st m A hu
  have B := X.cov.blocks i hi
  have hle : st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show st.vm.cu.toInt ≤ 0; omega
  have hb := A.between X.abi
  have h := X.cov.fits
  have hir := X.cov.wf.toPackedIrWf
  have hroom := X.room
  have himg := X.img
  have hpc := A.pc
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  obtain ⟨k, t, hk, run, hh⟩ := pure_desc_ooc cfgS hir h hi B.clear B.loop (.inl (by
    show (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat ≤ 1; omega)) (by omega) (by omega) X.abi hroom himg hpc hu hb
  refine ⟨_, st.vm, .now (stepPackedIr_cu_le_zero ir sys st hle), k, (t, m.2), hk,
    X64Arch.stepN_oracle_of_machine arch H m.2 run, observed_of_same hh ?_ ?_⟩ <;> simp [oocVm, hle]

/-- **A pure block**: arithmetic, frame loads and a branch, with no memory access that could trap or be missed.
    `fast` says that frame loads occur; they stay in the frame. -/
theorem broke_pure (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (hpure : isPureFixedSlotOocBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true)
    (hcost : plan.blocks[i]!.blockMaxCu.toNat = plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat)
    (hinner : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc + 1 < plan.blocks[i]!.endPc.toNat → Inner (ir.getSlot pc))
    (hloads : fast = false → ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat - 1 →
      ∀ w dst off, ir.getSlot pc ≠ .fastFrameLoad w dst off)
    (hframes : fast = true → Trjitt.Ir.FrameSafe ir) : Broke arch a ir plan fast H i := by
  intro vmE st m A hu
  have B := X.cov.blocks i hi
  have hb := A.between X.abi
  have h := X.cov.fits
  have hir := X.cov.wf.toPackedIrWf
  have hroom := X.room
  have himg := X.img
  have hpc := A.pc
  have hslots := X.cov.wf.slots_lt
  have hc := X.planWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hc
  have hsafe : X64ColdOoc.FrameSafe ir st.vm st.vm.pc (plan.blocks[i]!.endPc.toNat - 1) := by
    cases hq : fast with
    | false => exact .inl (by rw [hpc]; exact hloads hq)
    | true =>
      obtain ⟨-, -, HL, hI⟩ := A.live
      exact frameSafe_of_pos (hframes hq) X.cov.wf.noGaps (hI.mapped.flat_vaddr .stack (by decide)) (A.frame hq)
        (by omega)
  have hcold := A.cold
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  obtain ⟨vm, hd, k, t, hk, run, ho⟩ := pure_block_ooc cfgS hir h hi B.clear B.loop hpure hcost hinner (by omega) sys
    X.abi hroom himg hpc hcold hu hsafe hb
  exact ⟨_, vm, .of_doomed hd, k, (t, m.2), hk, X64Arch.stepN_oracle_of_machine arch H m.2 run, ho⟩

end Sim

#trjitt_verify_axioms broke_pure
#trjitt_verify_axioms coveredSim
#trjitt_verify_axioms covered_whole_run
#trjitt_verify_axioms broke_unit

end Trjitt.Backend.X64ProgramSim
