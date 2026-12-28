import Trjitt.Backend.Arm64Overrun
import Trjitt.Backend.Arm64SharedEdge
import Trjitt.Backend.Arm64KeyHot
import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64ReturnSites
import Trjitt.Backend.X64FrameSafe
import Trjitt.Ir.OkHalt

/-!
# Whole programs of covered blocks on ARM64

`coveredSim`: a `PackedSegmentSimSpec` for the image `compileArm64` writes, over the host machine with its
syscall and store-fault callbacks, from the C call to the return to the C caller. It holds for `Covered`
programs: blocks of arithmetic, division, loads and stores through the lookup helpers or straight into the
frame, direct branches,
direct and indirect calls at any depth, syscalls and `exit`.

A block is a list of slices, each behind the window checks it asks for. Two adjacent accesses may share a word, and a slice whose checks fail is replayed on
the stepper: the host is then ahead of the guest, which catches up without it (`Rel.ahead`).

The shape of the blocks is not assumed. That a block is a whole number of operations, that a transfer of
control ends it, and that control goes to block starts all come from `HeadsWf` (`PlanFlow`).

What a block does when the guest cannot pay for it, and what the host does in front of a slice with checks, are fields of the parameter `ColdTo`.

An indirect call may lead into the middle of a block. The cold stepper then runs the program's own text, one guest step
at a time, up to the next block, and calls it makes there return to it. Where the host stands meanwhile is the parameter
`W`; `Cold` is what the stepper owes.

Each guest step is matched on its own: the host stands at a block's label, in front of a slot, or, once the
guest cannot pay, at the label until the guest halts (`Rel`).
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Arm64Walk Trjitt.Backend.PlanFlow
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdMacro (HaltsAt Cacheless)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

export Trjitt.Backend.X64ProgramSim (Fated)

section Sim
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64}
  {O : ExitCode → VmState → ArmState × HostSide → Prop}

/-- The word block `i` starts at. -/
abbrev blockWord (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Nat := wordOf (fin ir plan).2 i.toUInt32

/-- **At the label of block `i`** with no debit outstanding. -/
structure AtBlock (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (i : Nat) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  lt   : i < plan.blocks.size
  pc   : st.vm.pc = plan.blocks[i]!.startPc.toNat
  live : Live ir plan env base sp ra fb st 0 (blockWord ir plan i) s

/-- The guest stack a program with unchecked frame accesses is entered with. -/
structure StackIn (ir : PackedIrProg) (vm : VmState) : Prop where
  writable : vm.mem.stack.writable = true
  covers   : StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm.mem.stack.data.size (vm.getReg 10)

/-- What is known of the guest: it was reached from an entry state, and the callback side `g` holds what only a
    syscall touches. -/
structure Guest (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (g : HostSide) : Prop where
  reach : Reach.Runs ir sys st
  side  : g = .of st.vm
  from' : ∃ vm0, EntryState ir vm0 ∧ (HasFrames ir → StackIn ir vm0) ∧ PackedReach ir sys { vm := vm0 } st ∧
    st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧ st.vm.mem.stack.writable = vm0.mem.stack.writable

/-- What is seen in the machine state alone. -/
abbrev Seen (O : ExitCode → VmState → ArmState → Prop) : ExitCode → VmState → ArmState × HostSide → Prop := fun code vm m => O code vm m.1

/-- **Where a cold path hands on a guest that can still pay**: behind block `i`, or in front of its last slot. -/
def Onward (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (i : Nat) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (st.vm.pc = plan.blocks[i]!.endPc.toNat ∧ Live ir plan env base sp ra fb st 0 (wordOf (fin ir plan).2 (pcToBlk ir plan plan.blocks[i]!.endPc.toNat)) s) ∨
    ∃ isl t si u, Front ir plan env base sp ra fb isl i t si u st s

/-- **At a slot control goes to**, with no debit outstanding: a block starts there, or the program ends. -/
structure Arrived (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  place : st.vm.pc = ir.numSlots ∨ st.vm.pc < ir.numSlots ∧ hotLeader ir st.vm.pc
  live  : Live ir plan env base sp ra fb st 0 (wordOf (fin ir plan).2 (pcToBlk ir plan st.vm.pc)) s

/-- **What an underfunded entry into block `i` does**: the guest halts somewhere in the block, out of compute
    or at a trap in front of that, and the host reports the same halt to the C caller. Or a cheap outcome of a macro leaves the guest enough to go on, at the end of the block, at its last slot, or over
    a comparison of two keys that the cold path made itself. -/
def BrokeTo (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (i : Nat) : Prop :=
  ∀ (st : PackedIrState) (m : ArmState × HostSide), Guest ir sys st m.2 → AtBlock ir plan env base sp ra fb i st m.1 → st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat →
    (∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ O code vm t) ∨
    (∃ c st1 k s1, GPath ir sys c st st1 ∧ Guest ir sys st1 m.2 ∧ StepN (oracleMachine H) k m (s1, m.2) ∧ Onward ir plan env base sp ra fb i st1 s1) ∨
    ∃ c st1 c' st2 k s2, GPath ir sys c st st1 ∧ Took ir sys c' st1 st2 ∧ Guest ir sys st2 m.2 ∧ StepN (oracleMachine H) k m (s2, m.2) ∧ Arrived ir plan env base sp ra fb st2 s2

abbrev Broke (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (i : Nat) : Prop := BrokeTo (Seen (Observed env.ctx sp ra)) ir plan H base sp ra fb i

theorem BrokeTo.mono {O' : ExitCode → VmState → ArmState × HostSide → Prop} {H : HostCallContract ir.version env sys} {i : Nat} (h : BrokeTo O ir plan H base sp ra fb i)
    (hO : ∀ {code vm t}, O code vm t → O' code vm t) : BrokeTo O' ir plan H base sp ra fb i := fun st m G A hu => by
  rcases h st m G A hu with ⟨code, vm, h1, k, t, h2, h3, h4⟩ | h
  · exact .inl ⟨code, vm, h1, k, t, h2, h3, hO h4⟩
  · exact .inr h

/-- **Where the host stands between two guest steps in the text**: in the stepper again, at a block's label, or on its way to the
    guest's halt. -/
def Stands (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState)
    (m : ArmState × HostSide) : Prop :=
  W st m.1 ∨ (∃ i, AtBlock ir plan env base sp ra fb i st m.1) ∨
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ O code vm t

/-- **In front of slice `k`** of block `i`, before its checks. -/
structure AtSlice (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (isl : Arm64Island) (i : Nat) (t : HotSt) (k : Nat) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  lt    : i < plan.blocks.size
  block : BlockAt ir plan isl i t
  pick  : (isl, t) = pickAt ir plan i
  idx   : k < plan.blocks[i]!.slices.size
  pc    : st.vm.pc = startAt ir plan i k
  live  : Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (word (sliceIn ir plan isl.islandId i t k)) s
  fund  : (left ir plan i (startAt ir plan i k) : Int) ≤ st.vm.cu.toInt

/-- **What the host does with the checks of slice `k`**, without a step of the guest: it stands behind them with the windows held. Or it has replayed the slice and stands
    behind it, where the guest will arrive, or, after a comparison of two keys, at the block the guest goes to. Or the replay met the guest's halt and reports it. -/
def Headed (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (isl : Arm64Island) (i : Nat) (t : HotSt) (k : Nat)
    (st : PackedIrState) (m : ArmState × HostSide) : Prop :=
  ∃ n u, StepN (oracleMachine H) n m (u, m.2) ∧
    ((Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (word (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k))) u ∧ Held ir.version env (checks ir plan i k) st u) ∨
     (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 m.2 ∧ st1.vm.pc = stopAt ir plan i k ∧ (left ir plan i (stopAt ir plan i k) : Int) ≤ st1.vm.cu.toInt ∧
        Live ir plan env base sp ra fb st1 (left ir plan i (stopAt ir plan i k)) (word (sliceIn ir plan isl.islandId i t (k + 1))) u) ∨
     (∃ c st1 c' st2, GPath ir sys c st st1 ∧ Took ir sys c' st1 st2 ∧ Guest ir sys st2 m.2 ∧ Arrived ir plan env base sp ra fb st2 u) ∨
     ∃ code vm, Fated ir sys code vm st ∧ ∃ n' v, 1 ≤ n' ∧ StepN (oracleMachine H) n' (u, m.2) v ∧ O code vm v)

/-- **What the cold stepper owes a program**: its underfunded blocks and, with `W` for the host in front of a word of the text, the way
    in from an indirect call, the way back into it from a callee, and one guest step. -/
structure ColdTo (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) : Prop where
  broke : ∀ i, i < plan.blocks.size → BrokeTo O ir plan H base sp ra fb i
  /-- The checks in front of a slice, with their miss stubs and the slice's replay. -/
  head  : ∀ {isl : Arm64Island} {i : Nat} {t : HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × HostSide}, Guest ir sys st m.2 → AtSlice ir plan env base sp ra fb isl i t k st m.1 →
            checks ir plan i k ≠ [] → Headed O ir plan H base sp ra fb isl i t k st m
  land  : ∀ {st : PackedIrState} {s : ArmState}, CallxLive ir plan → Landed ir plan env base sp ra fb st s → ∀ g, ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ W st t
  back  : ∀ {st : PackedIrState} {s : ArmState}, Resumed ir plan env base sp ra fb st s → ∀ g, ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb W st (t, g)
  text  : ∀ {st : PackedIrState} {s : ArmState}, Guest ir sys st (.of st.vm) → W st s →
    (∃ (st' : PackedIrState) (k : Nat) (t : ArmState), stepPackedIr ir sys st = .cont st' ∧ StepN (oracleMachine H) k (s, .of st.vm) (t, .of st'.vm) ∧
      (st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) ∧ Stands O ir plan H base sp ra fb W st' (t, .of st'.vm)) ∨
    ∃ (code : ExitCode) (vm : VmState) (k : Nat) (m' : ArmState × HostSide), stepPackedIr ir sys st = .halt code vm ∧ 1 ≤ k ∧ StepN (oracleMachine H) k (s, .of st.vm) m' ∧
      O code vm m'

abbrev Cold (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) : Prop := ColdTo (Seen (Observed env.ctx sp ra)) ir plan H base sp ra fb W

/-- **What the C caller is to see at the end** (`O`), from what it can read. `Observed` itself is an instance, and so is
    `Observed` with the guest's final memory (`Arm64ProgramMem`). An `ok` comes from an `exit` in the outermost
    activation, compiled or in the stepper, and there the host still holds the guest's memory. -/
structure Ends (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base sp ra fb : BitVec 64) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  observed : ∀ {code vm m}, O code vm m → Observed env.ctx sp ra code vm m.1
  failed   : ∀ {code vm m}, code ≠ .ok → Observed env.ctx sp ra code vm m.1 → O code vm m
  exit     : ∀ {st : PackedIrState} {L : X64HostOracle.HostLayout} {s t : ArmState}, EnvWf env → HostMem ir.version env L st.vm.mem fb.toNat s → Arm64FaultPath.EndKept env.ctx s.mem t →
               Observed env.ctx sp ra .ok { st.vm with cu := st.vm.cu - 1 } t → O .ok { st.vm with cu := st.vm.cu - 1 } (t, .of st.vm)

theorem Ends.refl : Ends (Seen (Observed env.ctx sp ra)) ir plan env sys base sp ra fb := ⟨id, fun _ h => h, fun _ _ _ h => h⟩

/-- Behind the last slot nothing ends with `ok`. -/
theorem past_not_ok {st : PackedIrState} {code : ExitCode} {vm : VmState} (h : ir.numSlots ≤ st.vm.pc) (hs : stepPackedIr ir sys st = .halt code vm) : code ≠ .ok := by
  rintro rfl
  unfold stepPackedIr at hs
  rw [ite_eq_left (show st.vm.pc ≥ ir.numSlots from h)] at hs
  split at hs <;> cases hs

/-- **The simulation relation.** -/
inductive Rel (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) : PackedIrState → ArmState × HostSide → Prop
  /-- The C caller has just called the image. -/
  | start {st : PackedIrState} {m : ArmState × HostSide} (vm : VmState) (hst : st = { vm := vm }) (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm)
      (hsp : r (.GPR 31#5) m.1 = sp) (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) : Rel O ir plan H base sp ra fb W st m

  | block {st : PackedIrState} {m : ArmState × HostSide} (i : Nat) (G : Guest ir sys st m.2) (h : AtBlock ir plan env base sp ra fb i st m.1) : Rel O ir plan H base sp ra fb W st m
  /-- In front of a slot. -/
  | slot {st : PackedIrState} {m : ArmState × HostSide} (isl : Arm64Island) (i : Nat) (t : HotSt) (si : Nat) (u : SlotSt) (G : Guest ir sys st m.2) (h : Front ir plan env base sp ra fb isl i t si u st m.1) : Rel O ir plan H base sp ra fb W st m
  /-- Behind the loads of a slice that hands its windows on to the next block. -/
  | edge {st : PackedIrState} {m : ArmState × HostSide} (isl : Arm64Island) (i : Nat) (t : HotSt) (G : Guest ir sys st m.2) (h : AtEdge ir plan env base sp ra fb isl i t st m.1) : Rel O ir plan H base sp ra fb W st m
  /-- The host has done the guest's next step already. -/
  | ahead {st : PackedIrState} {m : ArmState × HostSide} (c : Nat) (st' : PackedIrState) (h : Took ir sys c st st') (h' : Rel O ir plan H base sp ra fb W st' m) : Rel O ir plan H base sp ra fb W st m
  /-- In the stepper, in front of a word of the program's text. -/
  | text {st : PackedIrState} {m : ArmState × HostSide} (G : Guest ir sys st m.2) (h : W st m.1) : Rel O ir plan H base sp ra fb W st m
  /-- The guest cannot pay: the host waits for its halt. -/
  | broke {st : PackedIrState} {m : ArmState × HostSide} (code : ExitCode) (vm : VmState) (hd : Fated ir sys code vm st) (k : Nat) (t : ArmState × HostSide) (hk : 1 ≤ k)
      (run : StepN (oracleMachine H) k m t) (ho : O code vm t) : Rel O ir plan H base sp ra fb W st m

/-- One guest step matched by the host. -/
def Moves (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState) (m : ArmState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : ArmState × HostSide), Took ir sys c st st' ∧ StepN (oracleMachine H) k m m' ∧ Rel O ir plan H base sp ra fb W st' m') ∨
  (∃ (code : ExitCode) (vm' : VmState) (k : Nat) (m' : ArmState × HostSide), HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧
    O code vm' m')

variable {H : HostCallContract ir.version env sys} {W : PackedIrState → ArmState → Prop}

theorem Moves.trans {st : PackedIrState} {m m1 : ArmState × HostSide} {k : Nat} (h : StepN (oracleMachine H) k m m1) (h1 : Moves O ir plan H base sp ra fb W st m1) :
    Moves O ir plan H base sp ra fb W st m := by
  rcases h1 with ⟨c, st', k', m', h2, h3, h4⟩ | ⟨code, vm', k', m', h2, h3, h4, h5⟩
  · exact .inl ⟨c, st', _, m', h2, h.trans h3, h4⟩
  · exact .inr ⟨code, vm', _, m', h2, by omega, h.trans h4, h5⟩

theorem broke_moves {st : PackedIrState} {m t : ArmState × HostSide} {code : ExitCode} {vm : VmState} {k : Nat} (hd : Fated ir sys code vm st) (hk : 1 ≤ k)
    (run : StepN (oracleMachine H) k m t) (ho : O code vm t) : Moves O ir plan H base sp ra fb W st m := by
  cases hd with
  | now h => exact .inr ⟨_, _, k, t, h, hk, run, ho⟩
  | later h h' => exact .inl ⟨_, _, 0, m, h, .zero _, .broke code vm h' k t hk run ho⟩

/-- A state between slots is not back in the C caller: its frame is still on the native stack. -/
theorem live_not_halted {st : PackedIrState} {n i : Nat} {s : ArmState} {code : ExitCode} {vm : VmState} (h : Live ir plan env base sp ra fb st n i s) :
    ¬ Observed env.ctx sp ra code vm s := by
  intro ho
  obtain ⟨_, _, I, _⟩ := h.inv
  have h1 := I.sp_toNat
  rw [ho.sp, ← h.caller.top] at h1
  have h2 := I.site.top
  have h3 := I.site.wf.stack_canon
  unfold Trjitt.Emit.MemAndCallSim.HostSpan.canonicalLa48 Trjitt.Emit.MemAndCallSim.la48UserLimit at h3
  have : (fb + 192#64).toNat = fb.toNat + 192 := add_toNat (i := 192) (by omega)
  rw [this] at h1
  omega

/-! ## The guest's side of a step -/

/-- A step other than a syscall keeps what is known of the guest. -/
theorem Guest.step {st st' : PackedIrState} {g : HostSide} {c : Nat} (G : Guest ir sys st g) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hns : ∀ h, ir.getSlot st.vm.pc ≠ .callSyscall h) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem)
    (h : Took ir sys c st st') : Guest ir sys st' g := by
  obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
  have hl := layout_flat lay .stack
  have k := X64ReturnSites.stepOpView_side ir sys (ir.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := st') hns
  have hs := stepPackedIr_hot (sys := sys) hcu hpc hcold rfl
  rcases h with ⟨h, -⟩ | ⟨short, h, -⟩
  · exact ⟨.next G.reach h, G.side.trans (k.1 (hs ▸ h)).symm, vm0, f1, f2, .cont f3 h, hl.2.1.trans f4, hl.2.2.trans f5⟩
  · exact ⟨.span G.reach h, G.side.trans (k.2 _ _ (hs ▸ h)).symm, vm0, f1, f2, .contSpan f3 h, hl.2.1.trans f4, hl.2.2.trans f5⟩

/-- **Along a path** that left the callback side and the layout of memory alone. -/
theorem Guest.path {st st' : PackedIrState} {g : HostSide} {n : Nat} (G : Guest ir sys st g) (p : GPath ir sys n st st') (hs : HostSide.of st'.vm = .of st.vm) (lay : ExtMemLayoutEq st.vm.mem st'.vm.mem) :
    Guest ir sys st' g := by
  obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
  have hl := layout_flat lay .stack
  have key : ∀ {n : Nat} {a b : PackedIrState}, GPath ir sys n a b → Reach.Runs ir sys a → PackedReach ir sys { vm := vm0 } a → Reach.Runs ir sys b ∧ PackedReach ir sys { vm := vm0 } b := by
    intro n a b p
    induction p with
    | refl => exact fun h1 h2 => ⟨h1, h2⟩
    | step t _ ih =>
      intro h1 h2
      rcases t with ⟨h, -⟩ | ⟨_, h, -⟩
      · exact ih (.next h1 h) (.cont h2 h)
      · exact ih (.span h1 h) (.contSpan h2 h)
  obtain ⟨r1, r2⟩ := key p G.reach f3
  exact ⟨r1, G.side.trans hs.symm, vm0, f1, f2, r2, hl.2.1.trans f4, hl.2.2.trans f5⟩

/-- The guest's window cache is right, and empty in a program without explicit checks. -/
theorem Guest.valid {st : PackedIrState} {g : HostSide} (G : Guest ir sys st g) : PackedIrStateValid st := by
  obtain ⟨vm0, -, -, h, -, -⟩ := G.from'
  clear G
  induction h with
  | refl => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | @cont st st' _ h ih => exact (stepPackedIr_preserves_valid ir sys (st' := st') ih).1 h
  | @contSpan st st' n sv _ h ih => exact ((stepPackedIr_preserves_valid ir sys (st' := st') ih).2.1 n sv h).1
  | units c _ ih => exact ih

theorem Guest.cacheless {st : PackedIrState} {g : HostSide} (G : Guest ir sys st g) : Cacheless ir st := by
  obtain ⟨vm0, -, -, h, -, -⟩ := G.from'
  exact .reach h

/-- **The guest's frame lies in its stack**, in a program that counts on it. -/
theorem Guest.framePos (X : Setting ir plan H base fb) {st : PackedIrState} {g : HostSide} (G : Guest ir sys st g) (hF : HasFrames ir) :
    X64OpSimMem.FramePos ir.cfg.stackFrameSize st := by
  obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
  exact X64ColdOoc.framePos_of_reach (X.cov.frames hF) X.sysWf.pcWf (fun _ _ _ h => X.sysWf.fp h) f1.regsWf f1.frames rfl
    (by rw [f4]; exact (f2 hF).covers) f3 (f5.trans (f2 hF).writable)

/-- **A step in the text keeps what is known of the guest.** -/
theorem Guest.text {st st' : PackedIrState} {g : HostSide} (G : Guest ir sys st g) (h : stepPackedIr ir sys st = .cont st')
    (lay : st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) : Guest ir sys st' (.of st'.vm) := by
  obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
  exact ⟨.next G.reach h, rfl, vm0, f1, f2, .cont f3 h, lay.1.trans f4, lay.2.trans f5⟩

theorem Stands.rel {st : PackedIrState} {m : ArmState × HostSide} (h : Stands O ir plan H base sp ra fb W st m) (G : Guest ir sys st m.2) : Rel O ir plan H base sp ra fb W st m := by
  rcases h with h | ⟨i, h⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
  · exact .text G h
  · exact .block i G h
  · exact .broke code vm hd k t hk run ho

/-! ## Blocks -/

/-- A run that changes no register keeps the boundary. -/
theorem boundary_same {st : PackedIrState} {n : Nat} {s t : ArmState} (h : Boundary s st n) (hf : Arm64Frame defaultZoneMap 0 0 s t) : Boundary t st n := by
  have key : ∀ rn : BitVec 5, ((0 &&& regBit rn.toNat) == 0) = true := by decide
  exact ⟨hf.err, (hf.gpr _ (key _)).trans h.2.1, fun i => (hf.gpr _ (key _)).trans (h.2.2 i)⟩

theorem grew_block (isl : Arm64Island) (i : Nat) (t : HotSt) : Grew (blockHead plan i t).buf (blockNext ir plan isl.islandId isl.endBlk i t).buf := by
  have h := (slice_rest (ir := ir) (plan := plan) isl.islandId i t (Nat.zero_le _) 0 (fun _ => by unfold bodyAt; omega)).1.buf
  have e : Grew (blockSlots ir plan isl.islandId i t).buf (blockNext ir plan isl.islandId isl.endBlk i t).buf := by
    show Grew _ (islandJump _ _ _ _ _)
    unfold islandJump; infer_instance
  exact Grew.trans h e

theorem block_word (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) {isl : Arm64Island} {t : HotSt} (B : BlockAt ir plan isl i t) :
    t.buf.bytes.size = 4 * blockWord ir plan i := by
  have hB := X.cov.fits.blocks
  have k : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
  have g := k.trans (grew_block (ir := ir) isl i t)
  exact word_of_offset B.al (by rw [small_id (by omega)]; exact B.here) (Nat.le_trans g.le B.ext.bytesPrefix.1) X.cov.fits.code

/-- Every operation of a slice is charged for, and ends where the next one starts. -/
theorem Covered.meta (C : Covered ir plan) {i k q : Nat} (hi : i < plan.blocks.size) (hk : k < plan.blocks[i]!.slices.size) (hs : Strides ir (startAt ir plan i k) q) (hlt : q < stopAt ir plan i k) :
    opSlotStride (ir.getSlot q) = (ir.getSlot q).slotSpan ∧ (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan ∧ 1 ≤ (ir.getSlot q).maxCu := by
  have F := C.slices i hi k hk
  by_cases h : checks ir plan i k = []
  · exact (F.plain h q hs hlt).meta
  · exact (F.held h q hs hlt).meta

/-- **At a place control goes to**: a block starts there, or it is the end of the program. -/
theorem arrive (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {st : PackedIrState} {m : ArmState × HostSide} (reach : st.vm.pc < ir.numSlots → Reach.Runs ir sys st)
    (hl : st.vm.pc = ir.numSlots ∨ st.vm.pc < ir.numSlots ∧ hotLeader ir st.vm.pc)
    (L : Live ir plan env base sp ra fb st 0 (wordOf (fin ir plan).2 (pcToBlk ir plan st.vm.pc)) m.1) : Stands O ir plan H base sp ra fb W st m := by
  rcases hl with he | ⟨hlt, hl⟩
  · have e : pcToBlk ir plan st.vm.pc = fid plan 6 := by
      unfold pcToBlk
      have : (pcMap ir plan).size ≤ st.vm.pc := by rw [he, pcMap_size]; exact Nat.le_refl _
      exact ite_eq_right (Nat.not_lt.mpr this)
    rw [e] at L
    obtain ⟨code, vm, hs, k, t, hk, hh⟩ := overrun_run (sys := sys) X he L
    refine .inr (.inr ⟨code, vm, .now (.now hs), k, (t, m.2), ?_, stepN_oracle H m.2 hk, hO.failed (past_not_ok (Nat.le_of_eq he.symm) hs) (.of_haltRel hh)⟩)
    cases hk with
    | zero => exact absurd (.of_haltRel hh) (live_not_halted L)
    | succ _ _ => omega
  · obtain ⟨j, hj, e1, e2⟩ := pcToBlk_spec (ir := ir) (by have := X.cov.fits.blocks; omega) hlt (reached_block X.cov.canon X.sysWf.pcWf (reach hlt) hlt hl)
    rw [e2] at L
    exact .inr (.inl ⟨j, hj, e1.symm, L⟩)

/-- **Behind the last slot of block `i`.** -/
theorem last_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {i : Nat} (hi : i < plan.blocks.size) {st : PackedIrState} {m : ArmState × HostSide} (reach : st.vm.pc < ir.numSlots → Reach.Runs ir sys st)
    (hpc : st.vm.pc = plan.blocks[i]!.endPc.toNat) (L : Live ir plan env base sp ra fb st 0 (behind ir plan i) m.1) :
    ∃ k t, StepN (oracleMachine H) k m (t, m.2) ∧ Stands O ir plan H base sp ra fb W st (t, m.2) := by
  have B := Arm64ProgramSim.Fits.pick X.cov.fits hi
  generalize hq : pickAt ir plan i = q at B
  obtain ⟨isl, t⟩ := q
  dsimp only at B
  have eL : lastAt ir plan i = blockSlots ir plan isl.islandId i t := by unfold lastAt; rw [hq]
  unfold behind at L
  rw [eL] at L
  generalize hu : blockSlots ir plan isl.islandId i t = u at L
  have g0 : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
  have gu : Grew t.buf u.buf := by rw [← hu]; exact g0.trans (slice_rest (ir := ir) (plan := plan) isl.islandId i t (Nat.zero_le _) 0 (fun _ => by unfold bodyAt; omega)).1.buf
  have gt : Grew u.buf (blockNext ir plan isl.islandId isl.endBlk i t).buf := by
    rw [← hu]
    show Grew _ (islandJump _ _ _ _ _)
    unfold islandJump; infer_instance
  have ext := B.ext
  have small := Nat.lt_of_le_of_lt (Nat.le_trans gt.le ext.bytesPrefix.1) X.cov.fits.code
  have al := gu.al B.al
  have wfu := gu.wf small B.wf
  have hB := X.cov.fits.blocks
  have hz : u.buf.bytes.size = 4 * word u := by unfold word; omega
  have hbuf : (blockNext ir plan isl.islandId isl.endBlk i t).buf = islandJump ir plan (leaves plan isl.endBlk i) i u.buf := by rw [← hu]; rfl
  have hbd := X.cov.leads hi
  have hl : st.vm.pc = ir.numSlots ∨ st.vm.pc < ir.numSlots ∧ hotLeader ir st.vm.pc := by
    rw [hpc]
    have := hbd.le
    rcases hbd.stop with h | h
    · exact .inl h
    · by_cases he : plan.blocks[i]!.endPc.toNat = ir.numSlots
      · exact .inl he
      · exact .inr ⟨by omega, h⟩
  rw [hbuf] at ext
  by_cases hlast : leaves plan isl.endBlk i = true
  · have ej : islandJump ir plan (leaves plan isl.endBlk i) i u.buf = emitBToTarget u.buf (pcToBlk ir plan plan.blocks[i]!.endPc.toNat) := by
      unfold islandJump
      rw [ite_eq_left hlast]
      split
      · rename_i h
        unfold pcToBlk
        rw [ite_eq_right (by rw [pcMap_size]; omega)]
      · rfl
    rw [ej] at ext
    have lk := relocOk_link (i := word u) (len := 1) (op := encodeB 0#26) (kind := fixupB26) X.cov.reloc ext rfl hz (Nat.le_refl _) (by omega) (by decide)
    obtain ⟨k, s', hk, hf, ha⟩ := run_b (base := base) ⟨L.rel.1, wfu, hz, L.at'⟩ ext lk
    have q : Quiet st m.1 st s' := ⟨quietFrame hf (keeps_zero (fun _ => True)).2.2 rfl, rfl, rfl, rfl⟩
    have L' := L.quiet q (boundary_same L.rel hf) (j := wordOf (fin ir plan).2 (pcToBlk ir plan st.vm.pc)) (by rw [hpc]; exact ha) rfl L.cold
    exact ⟨k, s', stepN_oracle H m.2 hk, arrive X hO (m := (s', m.2)) reach hl L'⟩
  · have hlast' := Bool.eq_false_iff.mpr hlast
    simp only [leaves, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlast'
    have hin : i + 1 < isl.endBlk := by
      have := B.inside
      have := hlast'.1
      omega
    have hj1 : i + 1 < plan.blocks.size := Nat.lt_of_lt_of_le hin B.stop
    have hbuf' : islandJump ir plan (leaves plan isl.endBlk i) i u.buf = u.buf := by unfold islandJump; exact ite_eq_right hlast
    have e := B.next hin
    rw [hbuf, hbuf'] at e
    have hw : u.buf.bytes.size = 4 * blockWord ir plan (i + 1) :=
      word_of_offset al (by rw [small_id (by omega)]; exact e) (by have := ext.bytesPrefix.1; rwa [hbuf'] at this) X.cov.fits.code
    have hs : plan.blocks[i + 1]!.startPc.toNat = plan.blocks[i]!.endPc.toNat := congrArg _ hlast'.2
    refine ⟨0, m.1, .zero _, .inr (.inl ⟨i + 1, hj1, by rw [hpc, hs], ?_⟩)⟩
    rw [show blockWord ir plan (i + 1) = word u by omega]
    exact L

/-! ### From slice to slice -/

/-- The guest is behind the host by the steps of a path. -/
theorem Rel.behind {st st' : PackedIrState} {m : ArmState × HostSide} {n : Nat} (p : GPath ir sys n st st') (h : Rel O ir plan H base sp ra fb W st' m) : Rel O ir plan H base sp ra fb W st m := by
  induction p with
  | refl => exact h
  | step t _ ih => exact .ahead _ _ t (ih h)

/-- The host stands where the guest's next step can be matched: in front of a slot, ahead of the guest, or on its way to the guest's halt. -/
def Ready (O : ExitCode → VmState → ArmState × HostSide → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState) (m : ArmState × HostSide) : Prop :=
  (∃ isl i t si u, Guest ir sys st m.2 ∧ Front ir plan env base sp ra fb isl i t si u st m.1) ∨
  (∃ c st', Took ir sys c st st' ∧ Rel O ir plan H base sp ra fb W st' m) ∨
  ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ O code vm t

theorem Ready.rel {st : PackedIrState} {m : ArmState × HostSide} (h : Ready O ir plan H base sp ra fb W st m) : Rel O ir plan H base sp ra fb W st m := by
  rcases h with ⟨isl, i, t, si, u, G, h⟩ | ⟨c, st', h, h'⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
  · exact .slot isl i t si u G h
  · exact .ahead c st' h h'
  · exact .broke code vm hd k t hk run ho

/-- **Behind the last slot of slice `k`**, given what holds in front of the next one. -/
theorem leave_of (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {isl : Arm64Island} {i k : Nat} {t : HotSt} (hi : i < plan.blocks.size) (B : BlockAt ir plan isl i t)
    (hp : (isl, t) = pickAt ir plan i) (hk : k < plan.blocks[i]!.slices.size)
    (next : k + 1 < plan.blocks[i]!.slices.size → ∀ (st : PackedIrState) (m : ArmState × HostSide), Guest ir sys st m.2 → AtSlice ir plan env base sp ra fb isl i t (k + 1) st m.1 →
      ∃ n m', StepN (oracleMachine H) n m m' ∧ Ready O ir plan H base sp ra fb W st m')
    {st : PackedIrState} {m : ArmState × HostSide} (G : Guest ir sys st m.2) (hpc : st.vm.pc = stopAt ir plan i k) (hf : (left ir plan i (stopAt ir plan i k) : Int) ≤ st.vm.cu.toInt)
    (L : Live ir plan env base sp ra fb st (left ir plan i (stopAt ir plan i k)) (word (sliceIn ir plan isl.islandId i t (k + 1))) m.1) :
    ∃ n m', StepN (oracleMachine H) n m m' ∧ Rel O ir plan H base sp ra fb W st m' := by
  rcases (X.cov.shape hi hk).next with ⟨h1, -, e⟩ | ⟨h1, e⟩
  · obtain ⟨n, m', run, r⟩ := next h1 st m G ⟨hi, B, hp, h1, by rw [e]; exact hpc, by
      rw [e]
      exact L, by rw [e]; exact hf⟩
    exact ⟨n, m', run, r.rel⟩
  · have hz : left ir plan i (stopAt ir plan i k) = 0 := blockCuSum_of_ge ir (by omega)
    rw [hz] at L
    obtain ⟨n, m', r, S⟩ := last_moves (W := W) X hO (m := m) hi (fun _ => G.reach) (hpc.trans e) (by
      have ew : behind ir plan i = word (sliceIn ir plan isl.islandId i t (k + 1)) := by
        unfold behind word lastAt
        rw [← hp, slots_last isl.islandId i t h1]
      rw [ew]; exact L)
    exact ⟨n, (m', m.2), r, S.rel G⟩

/-- **In front of a slice.** -/
theorem enter_slice (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {isl : Arm64Island} {i : Nat} {t : HotSt} : ∀ (r k : Nat),
    plan.blocks[i]!.slices.size ≤ k + 1 + r → ∀ (st : PackedIrState) (m : ArmState × HostSide), Guest ir sys st m.2 → AtSlice ir plan env base sp ra fb isl i t k st m.1 →
      ∃ n m', StepN (oracleMachine H) n m m' ∧ Ready O ir plan H base sp ra fb W st m' := by
  intro r
  induction r with
  | zero => ?_
  | succ r ih => ?_
  all_goals
    intro k hr st m G A
    have S := X.cov.shape A.lt A.idx
    have I := inBlock_head X.cov A.lt A.block A.pick A.idx
    obtain ⟨e1, -⟩ := head_pc (ir := ir) (plan := plan) i k (sliceIn ir plan isl.islandId i t k)
    have front : ∀ {s : ArmState}, Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (word (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k))) s →
        Held ir.version env (checks ir plan i k) st s → Ready O ir plan H base sp ra fb W st (s, m.2) := fun L Hd =>
      .inl ⟨isl, i, t, k, _, G, I, by rw [e1]; exact S.lt, by rw [e1]; exact L, by rw [e1]; exact A.pc, by rw [e1]; exact A.fund, Hd⟩
    by_cases hc : checks ir plan i k = []
    · refine ⟨0, m, .zero _, front ?_ (by rw [hc]; exact fun _ h => absurd h List.not_mem_nil)⟩
      have ew : word (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)) = word (sliceIn ir plan isl.islandId i t k) := by unfold word; rw [head_plain _ hc]
      rw [ew]; exact A.live
    obtain ⟨n, u, run, ⟨L, Hd⟩ | ⟨c, st1, p, G1, q1, q2, L1⟩ | ⟨c, st1, c', st2, p, took, G1, h1⟩ | ⟨code, vm, hd, n', v, h1, h2, h3⟩⟩ := hcold.head G A hc
    · exact ⟨n, _, run, front L Hd⟩
    · have next : k + 1 < plan.blocks[i]!.slices.size → ∀ (st : PackedIrState) (m : ArmState × HostSide), Guest ir sys st m.2 → AtSlice ir plan env base sp ra fb isl i t (k + 1) st m.1 →
          ∃ n m', StepN (oracleMachine H) n m m' ∧ Ready O ir plan H base sp ra fb W st m' := by
        intro h1
        first
          | (exfalso; omega)
          | exact ih (k + 1) (by omega)
      obtain ⟨n', m', run', R⟩ := leave_of (W := W) X hO A.lt A.block A.pick A.idx next (m := (u, m.2)) G1 q1 q2 L1
      refine ⟨_, m', run.trans run', .inr (.inl ?_)⟩
      cases p with
      | refl => exact absurd (A.pc.symm.trans q1) (Nat.ne_of_lt S.lt)
      | step t p => exact ⟨_, _, t, R.behind p⟩
    · have R := (arrive (W := W) X hO (m := (u, m.2)) (fun _ => G1.reach) h1.place h1.live).rel G1
      cases p with
      | refl => exact ⟨n, _, run, .inr (.inl ⟨_, _, took, R⟩)⟩
      | step t p => exact ⟨n, _, run, .inr (.inl ⟨_, _, t, R.behind (p.trans (.step took (.refl _)))⟩)⟩
    · exact ⟨n, _, run, .inr (.inr ⟨code, vm, hd, n', v, h1, h2, h3⟩)⟩

/-- **Behind a slot**: in front of the next one, or on to the next slice or block. -/
theorem after_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {isl : Arm64Island} {i si : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState} {g : HostSide}
    (I : InBlock ir plan isl i t si u) (hle : u.pc ≤ stopAt ir plan i si) (G : Guest ir sys st g) (hpc : st.vm.pc = u.pc) (hf : (left ir plan i u.pc : Int) ≤ st.vm.cu.toInt)
    (L : Live ir plan env base sp ra fb st (left ir plan i u.pc) (word u) s) (Hd : u.pc < stopAt ir plan i si ∨ shares ir plan isl.islandId i si = true → Held ir.version env (checks ir plan i si) st s) :
    ∃ k m', StepN (oracleMachine H) k (s, g) m' ∧ Rel O ir plan H base sp ra fb W st m' := by
  by_cases hlt : u.pc < stopAt ir plan i si
  · exact ⟨0, (s, g), .zero _, .slot isl i t si u G ⟨I, hlt, L, hpc, hf, Hd (.inl hlt)⟩⟩
  · have he : u.pc = stopAt ir plan i si := by omega
    have eo := I.run.over (by omega)
    by_cases hs : shares ir plan isl.islandId i si = true
    · obtain ⟨rfl, -⟩ := shared_of I.lt hs
      exact ⟨0, (s, g), .zero _, .edge isl i t G ⟨I.lt, I.block, I.pick, hs, hpc.trans he, by rw [← he, ← eo]; exact L, by rw [← he]; exact hf, Hd (.inr hs)⟩⟩
    have hs := Bool.eq_false_iff.mpr hs
    refine leave_of X hO I.lt I.block I.pick I.idx (fun _ st m G A => enter_slice X hO hcold _ (si + 1) (Nat.le_add_left _ _) st m G A) (m := (s, g)) G (hpc.trans he) (by rw [← he]; exact hf) ?_
    rw [show word (sliceIn ir plan isl.islandId i t (si + 1)) = word (sliceOut ir plan isl.islandId i t si) by unfold word; rw [slots_next _ _ _ hs], ← he, ← eo]; exact L

theorem access_direct {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} (ha : (match op with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true)
    (h1 : gs = [] → SlotOk F op) (h2 : gs ≠ [] → heldSlot F gs op = true) : Direct F gs op := by
  by_cases hg : gs = []
  · have h := h1 hg
    unfold SlotOk at h
    cases op <;> simp only [Bool.false_eq_true] at ha <;>
      simp [aluSlot, divSlot, branchSlot, memSlot, Arm64OpSimMacro.macroSlot, Arm64OpSimMacro.condSlot, Arm64OpSimMacro.wideSlot, Arm64OpSimFrame.bumpOf] at h <;> first | exact .inl h | exact .inl h.1 | (exfalso; revert h; simp [frameSlot]) | skip
  · have h := h2 hg
    unfold heldSlot at h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · cases op <;> simp only [Bool.false_eq_true] at ha <;> exact absurd h (by simp [aluSlot])
    · cases op <;> simp only [Bool.false_eq_true] at ha <;> exact absurd h (by simp [Arm64OpSimMacro.macroSlot])
    · exact .inl h
    · exact .inr h
    · cases op <;> simp only [Bool.false_eq_true] at ha <;> exact absurd h (by simp [divSlot])
    · cases op <;> simp only [Bool.false_eq_true] at ha <;> exact absurd h (by simp [loadSlot])
    · cases op <;> simp only [Bool.false_eq_true] at ha <;> exact absurd h (by simp [Arm64OpSimMacro.condSlot])

/-- Only plain accesses share a word. -/
theorem pair_access {fixed : Bool} {pc stop : Nat} {p : Pair64} (h : selectPair64 ir fixed pc stop (ir.getSlot pc) = some p) :
    (match ir.getSlot pc with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true ∧
    (match ir.getSlot (pc + 1) with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true ∧
    pc + 1 < stop ∧ (ir.getSlot pc).slotStride = 1 := by
  unfold selectPair64 at h
  split at h
  · cases h
  rename_i hs
  refine (fun h' : _ ∧ _ ∧ _ => ⟨h'.1, h'.2.1, by omega, h'.2.2⟩) ?_
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e
       rw [e]
       repeat' split at h
       all_goals first
         | (cases h; done)
         | (rename_i e2 _; rw [e2]; exact ⟨rfl, rfl, rfl⟩)
         | (rename_i e2; rw [e2]; exact ⟨rfl, rfl, rfl⟩))

/-- **In front of a slot.** -/
theorem slot_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {isl : Arm64Island} {i si : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {m : ArmState × HostSide}
    (G : Guest ir sys st m.2) (F : Front ir plan env base sp ra fb isl i t si u st m.1) : Moves O ir plan H base sp ra fb W st m := by
  have S := F.blk.shape
  have str := F.blk.strideIn
  have fit := X.cov.slices i F.blk.lt si F.blk.idx
  -- the last slot of a slice that hands its windows on keeps them too
  have kept : shares ir plan isl.islandId i si = true → ∀ q, startAt ir plan i si ≤ q → q < stopAt ir plan i si → ∀ g ∈ checks ir plan i si, (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0 := fun hs q h1 h2 g hg => by
    obtain ⟨rfl, Sh⟩ := shared_of F.blk.lt hs
    exact Sh.base g hg (fit.wf g hg).1 q h1 h2
  cases two : pairAt ir plan i si u with
  | some p =>
    obtain ⟨a1, a2, hs1, st1⟩ := pair_access two
    have str1 : Strides ir (startAt ir plan i si) (u.pc + 1) := str.trans (by have := Strides.step (ir := ir) (a := u.pc) (.refl _); rwa [st1] at this)
    have hne : ∀ {gs : List WindowGuardPlan} {w : WindowGuardPlan}, w ∈ gs → gs ≠ [] := fun h e => by rw [e] at h; cases h
    obtain ⟨M1, M2, M3, M4, s1, s2, t', R⟩ := F.pair (K := u.pc + 2 < stopAt ir plan i si ∨ shares ir plan isl.islandId i si = true) X two G.valid (G.framePos X) (access_direct a1 (fun h => fit.plain h _ str F.inS) (fun h => (fit.held h _ str F.inS).alone a1))
      (access_direct a2 (fun h => fit.plain h _ str1 hs1) (fun h => (fit.held h _ str1 hs1).alone a2))
      (fun g hg => (fit.held (hne hg) _ str F.inS).base (by rw [st1]; exact hs1) g hg)
      (fun h g hg => h.elim (fun h => (fit.held (hne hg) _ str1 hs1).base (by
        have hm := (fit.held (hne hg) _ str1 hs1).meta
        have : (ir.getSlot (u.pc + 1)).slotStride = 1 := by revert a2; cases ir.getSlot (u.pc + 1) <;> first | exact fun h => absurd h Bool.false_ne_true | exact fun _ => rfl
        omega) g hg) (fun h => kept h _ str1.le hs1 g hg))
    have hbd := X.cov.bounds F.blk.lt
    have hin := F.blk.inside F.inS
    have hle := S.le
    have ns : ∀ q h, (match ir.getSlot q with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true → ir.getSlot q ≠ .callSyscall h := fun q h ha e => by
      rw [e] at ha; cases ha
    have hfund := F.fund
    have c1 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    have e1 := cu_pred_toInt (cu := st.vm.cu) (by omega)
    have c2 : ¬ s1.vm.cu ≤ 0 := by rw [R.cu1, Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    have e2 := cu_pred_toInt (cu := st.vm.cu - 1) (by omega)
    have T1 : Took ir sys 1 st s1 := .inl ⟨R.took1, rfl⟩
    have T2 : Took ir sys 1 s1 s2 := .inl ⟨R.took2, rfl⟩
    have G1 := G.step c1 (by rw [F.pc]; omega) F.live.cold (fun h => by rw [F.pc]; exact ns _ h a1) R.lay1 T1
    have G2 := G1.step c2 (by rw [R.pc1]; omega) R.cold1 (fun h => by rw [R.pc1]; exact ns _ h a2) R.lay2 T2
    have epc := (after_pair (isl := isl) F.inS two).2.1
    have I := F.blk.next' X.cov.fits F.inS (c := 2) (by rw [epc]; exact M3) M2 (by rw [epc]; show left ir plan i u.pc = 2 + left ir plan i (u.pc + 2); omega)
    obtain ⟨k, m', r2, rel⟩ := after_moves (g := m.2) X hO hcold I (by rw [epc]; exact M4) G2 (by rw [epc]; exact R.pc2) (by rw [epc, R.cu2, R.cu1, e2, e1]; omega) (by rw [epc]; exact R.live)
      (by rw [epc]; exact R.held)
    exact .inl ⟨1, s1, _, m', T1, (stepN_oracle H m.2 R.run).trans r2, .ahead 1 s2 T2 rel⟩
  | none =>
  have A := F.at two
  have hm := X.cov.meta F.blk.lt F.blk.idx str F.inS
  have hbd := X.cov.leads A.blk.lt
  have hcu := A.funded hm.2.2
  have pos : ∀ {code : ExitCode} {vm : VmState} {k : Nat} {t' : ArmState} {g' : HostSide}, StepN (oracleMachine H) k m (t', g') →
      Observed env.ctx sp ra code vm t' → 1 ≤ k := fun run ho => by
    cases run with
    | zero => exact absurd ho (live_not_halted A.live)
    | succ _ _ => omega
  by_cases hex : ir.getSlot u.pc = .exit ∧ st.vm.frames.size = 0
  · obtain ⟨hs, k, t', run, ho, kept⟩ := A.exit_ends X m.2 hex.1 hex.2
    obtain ⟨_, _, I, _⟩ := A.live.inv
    obtain ⟨_, -, hm⟩ := I.mapped
    exact .inr ⟨_, _, _, (t', m.2), .now hs, pos run ho, run, by rw [G.side]; exact hO.exit X.wf hm kept ho⟩
  have halts : ∀ {code : ExitCode} {vm : VmState} {k : Nat} {t' : ArmState} {g' : HostSide}, stepPackedIr ir sys st = .halt code vm →
      StepN (oracleMachine H) k m (t', g') → Observed env.ctx sp ra code vm t' → code ≠ .ok → Moves O ir plan H base sp ra fb W st m :=
    fun hs run ho ne => .inr ⟨_, _, _, _, .now hs, pos run ho, run, hO.failed ne ho⟩
  by_cases hsc : ∃ h, ir.getSlot u.pc = .callSyscall h
  · obtain ⟨hash, hop⟩ := hsc
    have em : (m.1, HostSide.of st.vm) = m := by rw [← G.side]
    have hend := (A.last X (by rw [hop]; rfl)).1
    rw [hop] at hend
    rcases A.syscall X hop with ⟨st', k, t', took, run, pc, stk, live⟩ | ⟨code, vm, k, t', g', hs, ne, run, ho⟩
    · rw [em] at run
      have G' : Guest ir sys st' (.of st'.vm) := by
        obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
        rcases took with ⟨h, -⟩ | ⟨_, h, -⟩
        · exact ⟨.next G.reach h, rfl, vm0, f1, f2, .cont f3 h, stk.1.trans f4, stk.2.trans f5⟩
        · exact ⟨.span G.reach h, rfl, vm0, f1, f2, .contSpan f3 h, stk.1.trans f4, stk.2.trans f5⟩
      obtain ⟨k', m', r2, S⟩ := last_moves (W := W) X hO (m := (t', .of st'.vm)) A.blk.lt (fun _ => G'.reach) (by rw [pc, A.pc]; exact hend) live
      exact .inl ⟨_, _, _, (m', .of st'.vm), took, run.trans r2, S.rel G'⟩
    · rw [em] at run
      exact halts hs run ho ne
  have hns : ∀ h, ir.getSlot u.pc ≠ .callSyscall h := fun h e => hsc ⟨h, e⟩
  have G' : ∀ {c : Nat} {st' : PackedIrState}, ExtMemLayoutEq st.vm.mem st'.vm.mem → Took ir sys c st st' → Guest ir sys st' m.2 :=
    fun lay took => G.step hcu (A.num X) A.live.cold (by rw [A.pc]; exact hns) lay took
  by_cases hky : KeyIn ir (checks ir plan i si) u.pc
  · obtain ⟨c, st', k, t', taken, took, run, emem, place, fall, live⟩ := A.key X m.2 G.cacheless F.held hky
    have hop : (ir.getSlot u.pc).isBlockTerminator = true ∧ opSlotStride (ir.getSlot u.pc) = (ir.getSlot u.pc).slotSpan ∧ (ir.getSlot u.pc).slotStride = (ir.getSlot u.pc).slotSpan := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := hky
      rw [h]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hend, hn⟩ := A.last X hop.1
    have G1 := G' (lay_of_eq emem) took
    rw [hn] at live
    cases taken with
    | true => exact .inl ⟨_, _, _, _, took, run, (arrive X hO (m := (t', m.2)) (fun _ => G1.reach) place live).rel G1⟩
    | false =>
      rw [ite_eq_right (by decide), ← A.behind_eq X hop.2 hop.1] at live
      obtain ⟨k', m', r2, S'⟩ := last_moves (W := W) X hO (m := (t', m.2)) A.blk.lt (fun _ => G1.reach) ((fall rfl).trans (by rw [← hop.2.2]; exact hend)) live
      exact .inl ⟨_, _, _, (m', m.2), took, run.trans r2, S'.rel G1⟩
  by_cases hpr : checks ir plan i si ≠ [] ∧ pairHeld ir (checks ir plan i si) u.pc = true
  · obtain ⟨st', t', k, took, run, lay, pc, cu, live, keep⟩ := A.pair X G.cacheless F.held hpr.2
    obtain ⟨-, p2, p3, p4, -⟩ := pairHeld_meta hpr.2
    obtain ⟨-, -, e3, -⟩ := after_buf (isl := isl) F.inS two
    rw [hm.1, p3] at e3
    have I := F.blk.next X.cov.fits F.inS two hm
    have hle : (after ir plan isl i si u).pc ≤ stopAt ir plan i si := by
      rw [e3, ← p2]; exact strides_next (str.tail S.run (Nat.le_of_lt F.inS)) F.inS
    have hfund := A.fund
    rw [p2, ← e3] at live hfund
    obtain ⟨k', m', r2, rel⟩ := after_moves (g := m.2) X hO hcold I hle (G' lay took) (pc.trans e3.symm) (by omega) live (fun hlt => keep
      (hlt.elim (fun hlt => (fit.held hpr.1 _ str F.inS).base (by rw [p2, ← e3]; exact hlt)) (fun h => kept h _ str.le F.inS)))
    exact .inl ⟨_, _, _, m', took, (stepN_oracle H m.2 run).trans r2, rel⟩
  have R : StepRes ir plan H base sp ra fb st m.2 m.1 (left ir plan i (u.pc + (ir.getSlot u.pc).slotStride) + (ir.getSlot u.pc).maxCu) (u.pc + (ir.getSlot u.pc).slotSpan) (word (after ir plan isl i si u)) := by
    by_cases hc : checks ir plan i si = []
    · exact A.step X m.2 (fit.plain hc _ str F.inS) hns (fun r h => by
        have h' : ir.getSlot st.vm.pc = .callReg r := by rw [A.pc]; exact h
        exact ⟨(X.cov.callx (A.num X) h').1, Reach.runs_callReg X.sysWf.pcWf G.reach (A.num X) h' _⟩) (G.framePos X)
        (fun hF _ h => (G.text h ⟨rfl, rfl⟩).framePos X hF)
    · exact A.held X m.2 G.valid F.held (((fit.held hc _ str F.inS).slot.resolve_right hky).resolve_right fun h => hpr ⟨hc, h⟩) (G.framePos X)
  cases R with
  | on hc took run lay pc cu live win =>
    rename_i c k st' t'
    rw [A.pc] at hc live win
    rw [Nat.add_sub_cancel] at live
    obtain ⟨-, -, e3, -⟩ := after_buf (isl := isl) F.inS two
    rw [hm.1] at e3
    have I := F.blk.next X.cov.fits F.inS two hm
    have hle : (after ir plan isl i si u).pc ≤ stopAt ir plan i si := by
      rw [e3, ← hm.2.1]; exact strides_next (str.tail S.run (Nat.le_of_lt F.inS)) F.inS
    have hfund := A.fund
    rw [hm.2.1, ← e3] at live hfund
    obtain ⟨k', m', r2, rel⟩ := after_moves (g := m.2) X hO hcold I hle (G' lay took) (pc.trans e3.symm) (by omega) live (fun hlt => by
      by_cases hc : checks ir plan i si = []
      · rw [hc]; exact fun _ h => absurd h List.not_mem_nil
      · have Hk := fit.held hc _ str F.inS
        exact win _ ((Hk.slot.resolve_right hky).resolve_right fun h => hpr ⟨hc, h⟩) F.held (hlt.elim (fun hlt => Hk.base (by rw [hm.2.1, ← e3]; exact hlt)) (fun h => kept h _ str.le F.inS)))
    exact .inl ⟨_, _, _, m', took, run.trans r2, rel⟩
  | jump hc took run lay ends lands inside live =>
    rw [A.pc] at hc ends lands
    subst hc
    rw [(A.last X ends).2, Nat.zero_add, Nat.sub_self] at live
    exact .inl ⟨_, _, _, _, took, run, (arrive X hO (m := (_, m.2)) (fun _ => (G' lay took).reach) (.inr ⟨inside, hbd.lands X.cov.heads A.blk.strides A.lt ends lands inside⟩) live).rel (G' lay took)⟩
  | back hc took run lay ends site live =>
    rename_i c k i' st' t'
    rw [A.pc] at hc
    subst hc
    rw [A.pc] at ends
    rw [(A.last X ends).2, Nat.zero_add, Nat.sub_self] at live
    obtain ⟨k', m', r2, S⟩ := last_moves (W := W) X hO (m := (t', m.2)) site.lt (fun _ => (G' lay took).reach) site.stop.symm live
    exact .inl ⟨_, _, _, (m', m.2), took, run.trans r2, S.rel (G' lay took)⟩
  | answered hc took path run side lay ends site live =>
    rename_i c n' k i' st1 stF t'
    rw [A.pc] at hc
    subst hc
    rw [A.pc] at ends
    rw [(A.last X ends).2, Nat.zero_add, Nat.sub_self] at live
    have GF : Guest ir sys stF m.2 := G.path (.step took path) side lay
    obtain ⟨k', m', r2, S⟩ := last_moves (W := W) X hO (m := (t', m.2)) site.lt (fun _ => GF.reach) site.stop.symm live
    exact .inl ⟨_, _, _, (m', m.2), took, run.trans r2, Rel.behind path (S.rel GF)⟩
  | enter hc took run lay ends lt pc live =>
    rw [A.pc] at hc ends
    subst hc
    rw [(A.last X ends).2, Nat.zero_add, Nat.sub_self] at live
    exact .inl ⟨_, _, _, _, took, run, .block _ (G' lay took) ⟨lt, pc, live⟩⟩
  | middle hc took run lay hcr h =>
    rename_i c k st' t'
    obtain ⟨k', t2, r2, w⟩ := hcold.land hcr h m.2
    exact .inl ⟨_, _, _, (t2, m.2), took, run.trans r2, .text (G' lay took) w⟩
  | resume hc took run lay h =>
    rename_i c k st' t'
    obtain ⟨k', t2, r2, w⟩ := hcold.back h m.2
    exact .inl ⟨_, _, _, (t2, m.2), took, run.trans r2, w.rel (G' lay took)⟩
  | halt hs run ho =>
    refine halts hs run ho ?_
    rintro rfl
    -- Neither a callback nor the outermost exit. The guest step cannot be successful.
    have step := hs
    unfold stepPackedIr at step
    rw [ite_eq_right (Nat.not_le.mpr (A.num X)), ite_eq_right hcu, A.live.cold] at step
    obtain ⟨hop, hf, -⟩ := stepOpView_ok (st := { st with coldMidBlock := false })
      (.inl (by rw [A.pc]; exact hns)) step
    exact hex ⟨by rw [← A.pc]; exact hop, hf⟩

/-- The word of the out-of-compute stub of block `i`. -/
abbrev oocWord (ir : PackedIrProg) (plan : MachPlan) (t : HotSt) : Nat := wordOf (fin ir plan).2 t.offs.size.toUInt32

/-- **The header of block `i`** debits the block's cost, or goes to its out-of-compute stub. -/
theorem header (X : Setting ir plan H base fb) {isl : Arm64Island} {i : Nat} {t : HotSt} (hi : i < plan.blocks.size) (B : BlockAt ir plan isl i t)
    {st : PackedIrState} {s : ArmState} (L : Live ir plan env base sp ra fb st 0 (blockWord ir plan i) s) :
    ∃ k s', StepN arm64HostMachine k s s' ∧ Live ir plan env base sp ra fb st plan.blocks[i]!.blockMaxCu.toNat
      (if st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat then oocWord ir plan t else word (blockHead plan i t)) s' := by
  have hb := X.cov.bounds hi
  have g := grew_block (ir := ir) (plan := plan) isl i t
  have hw := block_word X hi B
  have R := X.cov.reloc
  have ext : CodeBufExtends (emitBlockHeaderToBuf t.buf plan.blocks[i]!.blockMaxCu t.offs.size.toUInt32) (fin ir plan).1 := by
    have := (g.ext (Nat.lt_of_le_of_lt B.ext.bytesPrefix.1 X.cov.fits.code)).trans B.ext
    unfold blockHead at this
    dsimp only at this
    rwa [set_size] at this
  have hsz : (blockHead plan i t).buf.bytes.size = t.buf.bytes.size + 4 * measureBlockHeaderWords plan.blocks[i]!.blockMaxCu := emitBlockHeaderToBuf_size _ _ _
  have pos : 0 < plan.blocks[i]!.blockMaxCu.toNat := by
    rw [X.cov.cost hi, blockCuSum_of_lt ir hb.1]
    obtain ⟨h0, h1⟩ := X.cov.first hi
    have := (X.cov.meta hi h0 (.refl _) (X.cov.shape hi h0).lt).2.2
    rw [h1] at this
    omega
  have hword : word (blockHead plan i t) = blockWord ir plan i + measureBlockHeaderWords plan.blocks[i]!.blockMaxCu := by
    unfold word; rw [hsz, hw]; omega
  have fin' : ∀ {k : Nat} {s' : ArmState} {q : Nat}, StepN arm64HostMachine k s s' → Boundary s' st plan.blocks[i]!.blockMaxCu.toNat →
      AtWord base (image ir plan) q s' → Arm64Frame defaultZoneMap scratchMask 0 s s' → Live ir plan env base sp ra fb st plan.blocks[i]!.blockMaxCu.toNat q s' :=
    fun _ hr ha hf => L.quiet ⟨hf, rfl, rfl, rfl⟩ hr ha rfl L.cold
  unfold measureBlockHeaderWords at hword
  dsimp only at hword
  have hne : (plan.blocks[i]!.blockMaxCu.toNat == 0) = false := beq_false_of_ne (by omega)
  rw [hne] at hword
  simp only [Bool.false_eq_true, ↓reduceIte] at hword
  by_cases small : plan.blocks[i]!.blockMaxCu.toNat < 4096
  · rw [ite_eq_left small] at hword
    have ext' := ext
    unfold emitBlockHeaderToBuf at ext'
    dsimp only at ext'
    rw [hne] at ext'
    simp only [Bool.false_eq_true, ↓reduceIte, small] at ext'
    have site := relocOk_site (b' := t.buf.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 plan.blocks[i]!.blockMaxCu.toNat)))
      (op := encodeBcond Cond.lt 0#19) (kind := fixupBcond19) (q := blockWord ir plan i + 1) R ext' rfl (by rw [emitArm64Word_size, hw]; omega) (by rw [emitArm64Word_size, hw]; omega)
    obtain ⟨s', h1, h2, h3, h4⟩ := sim_header_small base plan.blocks[i]!.blockMaxCu pos small B.wf site ext L.rel L.at'
    refine ⟨2, s', h1, fin' h1 h2 ?_ h4⟩
    rw [hword]; exact h3
  · rw [ite_eq_right small] at hword
    have ext' := ext
    unfold emitBlockHeaderToBuf at ext'
    dsimp only at ext'
    rw [hne] at ext'
    simp only [Bool.false_eq_true, ↓reduceIte, small] at ext'
    have hz2 : ((emitMovImm64ToBuf t.buf xTmp1 plan.blocks[i]!.blockMaxCu.toUInt64).emitArm64Word (encodeSubsReg64 xCu xCu xTmp1)).bytes.size =
        4 * (blockWord ir plan i + measureMovImm64Words plan.blocks[i]!.blockMaxCu.toUInt64 + 1) := by
      rw [emitArm64Word_size, emitMovImm64ToBuf_size, hw]; omega
    have site := relocOk_site (op := encodeBcond Cond.lt 0#19) (kind := fixupBcond19) R ext' rfl hz2 hz2
    obtain ⟨s', h1, h2, h3, h4⟩ := sim_header_large base plan.blocks[i]!.blockMaxCu (by omega) B.wf hw site ext L.rel L.at'
    refine ⟨_, s', h1, fin' h1 h2 ?_ h4⟩
    rw [hword, ← Nat.add_assoc]; exact h3

/-- **Over a shared edge.** -/
theorem edge_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {isl : Arm64Island} {i : Nat} {t : HotSt} {st : PackedIrState} {m : ArmState × HostSide}
    (G : Guest ir sys st m.2) (E : AtEdge ir plan env base sp ra fb isl i t st m.1) : Moves O ir plan H base sp ra fb W st m := by
  obtain ⟨-, Sh⟩ := shared_of E.lt E.share
  have hbd := X.cov.bounds E.lt
  have hstop := Sh.stop
  have S := X.cov.shape E.lt (X.cov.first E.lt).1
  have hlt : stopAt ir plan i 0 < plan.blocks[i]!.endPc.toNat := by omega
  obtain ⟨-, one, -, -, hns⟩ := jcc_meta Sh.branch
  have hf := E.fund
  have hl := blockCuSum_of_lt ir hlt
  obtain ⟨st', k, s', took, run, lay, R⟩ := edge_step (sys := sys) (H := H) X E
  have G' := G.step (by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; unfold left at hf; omega) (by rw [E.pc]; omega) E.live.cold (fun h => by rw [E.pc]; exact hns h) lay took
  refine .inl ⟨_, st', k, (s', m.2), took, stepN_oracle H m.2 run, ?_⟩
  cases R with
  | jump ends lands inside live =>
    exact (arrive X hO (m := (s', m.2)) (fun _ => G'.reach) (.inr ⟨inside, (X.cov.leads E.lt).lands X.cov.heads (S.lead.trans S.run) hlt ends lands inside⟩) live).rel G'
  | label lt pc live => exact .block (i + 1) G' ⟨lt, pc, live⟩
  | front isl' t' u h => exact .slot isl' (i + 1) t' 0 u G' h

/-- What is ready is matched. -/
theorem Ready.moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {st : PackedIrState} {m : ArmState × HostSide} (h : Ready O ir plan H base sp ra fb W st m) :
    Moves O ir plan H base sp ra fb W st m := by
  rcases h with ⟨isl, i, t, si, u, G, h⟩ | ⟨c, st', h, h'⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
  · exact slot_moves X hO hcold G h
  · exact .inl ⟨c, st', 0, m, h, .zero _, h'⟩
  · exact broke_moves hd hk run ho

/-- **At a block's label.** -/
theorem block_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {i : Nat} {st : PackedIrState}
    {m : ArmState × HostSide} (G : Guest ir sys st m.2) (A : AtBlock ir plan env base sp ra fb i st m.1) : Moves O ir plan H base sp ra fb W st m := by
  by_cases hu : st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat
  · rcases hcold.broke i A.lt st m G A hu with ⟨_, vm, hd, k, t, hk, run, ho⟩ | h
    · exact broke_moves hd hk run ho
    rcases h.symm with ⟨c, st1, c', st2, k, s2, p, took, G2, run, h⟩ | ⟨c, st1, k, s1, p, G1, run, h⟩
    · have R := (arrive (W := W) X hO (m := (s2, m.2)) (fun _ => G2.reach) h.place h.live).rel G2
      cases p with
      | refl => exact .inl ⟨_, _, k, (s2, m.2), took, run, R⟩
      | step took1 p => exact .inl ⟨_, _, k, (s2, m.2), took1, run, .behind (p.trans (.step took (.refl _))) R⟩
    have B := X.cov.leads A.lt
    cases p with
    | refl =>
      rcases h with ⟨e, -⟩ | ⟨isl, t, si, u, F⟩
      · exact absurd (A.pc.symm.trans e) (Nat.ne_of_lt B.lt)
      · exact (slot_moves (m := (s1, m.2)) X hO hcold G1 F).trans run
    | step took p =>
      refine .inl ⟨_, _, k, (s1, m.2), took, run, .behind p ?_⟩
      rcases h with ⟨e, L⟩ | ⟨isl, t, si, u, F⟩
      · refine (arrive (W := W) X hO (m := (s1, m.2)) (fun _ => G1.reach) ?_ (by rw [e]; exact L)).rel G1
        have hle := B.le
        rw [e]
        rcases Nat.lt_or_eq_of_le hle with hlt | he
        · exact .inr ⟨hlt, B.stop.resolve_left (Nat.ne_of_lt hlt)⟩
        · exact .inl he
      · exact .slot isl i t si u G1 F
  · have B := Arm64ProgramSim.Fits.pick X.cov.fits A.lt
    generalize hq : pickAt ir plan i = q at B
    obtain ⟨isl, t⟩ := q
    dsimp only at B
    obtain ⟨k, s', run, L⟩ := header X A.lt B A.live
    rw [ite_eq_right hu] at L
    obtain ⟨h0, h1⟩ := X.cov.first A.lt
    have hc : left ir plan i (startAt ir plan i 0) = plan.blocks[i]!.blockMaxCu.toNat := by rw [h1]; exact (X.cov.cost A.lt).symm
    obtain ⟨n, m', r2, R⟩ := enter_slice (W := W) X hO hcold _ 0 (Nat.le_add_left _ _) st (s', m.2) G (t := t) (isl := isl) (i := i) ⟨A.lt, B, hq.symm, h0, A.pc.trans h1.symm, by rw [hc]; exact L, by rw [hc]; omega⟩
    exact ((R.moves X hO hcold).trans r2).trans (stepN_oracle H m.2 run)

/-! ## The C call -/

/-- **From the C caller** to the entry block. -/
theorem start_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {vm : VmState} (he : EntryState ir vm)
    (hz : 11 ≤ vm.regs.size) {m : ArmState × HostSide} (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm) (hsp : r (.GPR 31#5) m.1 = sp) (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) :
    Moves O ir plan H base sp ra fb W { vm := vm } m := by
  obtain ⟨j, hj, hs, hE⟩ := X.cov.entry
  obtain ⟨w, z, ext⟩ := X.cov.fits.prologue
  have hv := vers X
  rw [hv.1, hv.2] at ext
  obtain ⟨k, t, L, run, rel, ha, I, C'⟩ := prologue_entry_linked (i := 0) X.cov.reloc (stk ir plan base fun _ => false) plan.hasInternalCalls X.cov.wf.noGaps C he.frames w z ext hat
  rw [hsp] at C'
  refine Moves.trans (m1 := (t, m.2)) (stepN_oracle H m.2 run) (block_moves X hO hcold (i := j) ⟨.entry he, hg, vm, he, hF, .refl, rfl, rfl⟩
    ⟨hj, he.pc.trans hs.symm, rel, ?_, ?_, C', hz, rfl⟩)
  · show AtWord base (image ir plan) (wordOf (fin ir plan).2 j.toUInt32) t
    rw [← hE]; exact ha
  · rw [hv.1, hv.2]; exact ⟨_, _, I, by rw [he.frames]; exact .nil⟩

/-- Every state of the relation has a match for the guest's next step. -/
theorem rel_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {st : PackedIrState} {m : ArmState × HostSide}
    (h : Rel O ir plan H base sp ra fb W st m) : Moves O ir plan H base sp ra fb W st m := by
  cases h with
  | start vm hst he hz hg hF hsp hat C => subst hst; exact start_moves X hO hcold he hz hg hF hsp hat C
  | block i G h => exact block_moves X hO hcold G h
  | slot isl i t si u G h => exact slot_moves X hO hcold G h
  | edge isl i t G h => exact edge_moves X hO G h
  | ahead c st' h h' => exact .inl ⟨c, st', 0, m, h, .zero _, h'⟩
  | text G h =>
    obtain ⟨s, g⟩ := m
    have G0 : Guest ir sys st g := G
    obtain rfl : g = .of st.vm := G0.side
    rcases hcold.text G0 h with ⟨st', k, t, hs, run, lay, w⟩ | ⟨code, vm, k, m', hs, hk, run, ho⟩
    · exact .inl ⟨1, _, _, _, .inl ⟨hs, rfl⟩, run, w.rel (G0.text hs lay)⟩
    · exact .inr ⟨_, _, _, _, .now hs, hk, run, ho⟩
  | broke code vm hd k t hk run ho => exact broke_moves hd hk run ho

/-! ## The simulation -/

theorem path_refl {st0 st : PackedIrState} (h : PackedUnitPath packedSemantics ir sys (fun _ => true) st0 st) : st = st0 := by
  cases h with
  | refl => rfl
  | snoc _ h _ => cases h

/-- **The compiled image simulates a covered program**, from the C call on. -/
def coveredSim (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) :
    PackedSegmentSimSpec (oracleMachine H) packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := Rel O ir plan H base sp ra fb W
  haltRel := fun code vm m => O code vm m
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho⟩

/-- **Whole runs.** A C call of a covered program's image returns to the C caller, who sees `O`, unless the
    guest's own fuel ran out first. -/
theorem covered_ends (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : ArmState × HostSide} (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm) (hsp : r (.GPR 31#5) m.1 = sp)
    (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ O code vmF m') ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  packedSegmentSim_whole_run (coveredSim X hO hcold) fuel vm m (Rel.start vm rfl he hz hg hF hsp hat C) hrun

/-- **Whole runs.** A C call of a covered program's image returns with the exit code, meter, halt pc and result
    of the guest's run, unless the guest's own fuel ran out first. -/
theorem covered_whole_run (X : Setting ir plan H base fb) (hcold : Cold ir plan H base sp ra fb W) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : ArmState × HostSide} (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm) (hsp : r (.GPR 31#5) m.1 = sp)
    (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ Observed env.ctx sp ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  covered_ends X .refl hcold fuel he hz hg hF hsp hat C hrun

end Sim

#trjitt_verify_axioms At.step
#trjitt_verify_axioms enter_slice
#trjitt_verify_axioms slot_moves
#trjitt_verify_axioms coveredSim
#trjitt_verify_axioms covered_ends
#trjitt_verify_axioms covered_whole_run

end Trjitt.Backend.Arm64ProgramSim
