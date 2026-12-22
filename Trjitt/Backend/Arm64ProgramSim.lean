import Trjitt.Backend.Arm64Overrun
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

The shape of the blocks is not assumed. That a block is a whole number of operations, that a transfer of
control ends it, and that control goes to block starts all come from `HeadsWf` (`PlanFlow`).

What a block does when the guest cannot pay for it is the parameter `Broke`. `Arm64OocSim` supplies it for
blocks of cost one and for blocks without memory accesses.

An indirect call may lead into the middle of a block. The cold stepper then runs the program's own text, one guest step
at a time, up to the next block, and calls it makes there return to it. Where the host stands meanwhile is the parameter
`W`; `Cold` is what the stepper owes.

Each guest step is matched on its own: the host stands at a block's label, in front of a slot, or, once the
guest cannot pay, at the label until the guest halts (`Rel`).
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Arm64Walk Trjitt.Backend.PlanFlow
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

section Sim
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64}
  {O : ExitCode → VmState → ArmState → Prop}

/-- The word block `i` starts at. -/
abbrev blockWord (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Nat := wordOf (fin ir plan).2 i.toUInt32

/-- **At the label of block `i`** with no debit outstanding. -/
structure AtBlock (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (i : Nat) (st : PackedIrState) (s : ArmState) : Prop where
  lt   : i < plan.blocks.size
  pc   : st.vm.pc = plan.blocks[i]!.startPc.toNat
  live : Live ir plan env base sp ra fb st 0 (blockWord ir plan i) s

/-- The guest halts with `code` in `vm`, some steps from here. -/
inductive Fated (ir : PackedIrProg) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) : PackedIrState → Prop
  | now {st : PackedIrState} (h : stepPackedIr ir sys st = .halt code vm) : Fated ir sys code vm st
  | later {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') (h' : Fated ir sys code vm st') : Fated ir sys code vm st

/-- **What an underfunded entry into block `i` does**: the guest halts somewhere in the block, out of compute
    or at a trap in front of that, and the host reports the same halt to the C caller. -/
def BrokeTo (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (i : Nat) : Prop :=
  ∀ (st : PackedIrState) (m : ArmState × HostSide), AtBlock ir plan env base sp ra fb i st m.1 → st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat →
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ O code vm t.1

abbrev Broke (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (i : Nat) : Prop := BrokeTo (Observed env.ctx sp ra) ir plan H base sp ra fb i

theorem BrokeTo.mono {O' : ExitCode → VmState → ArmState → Prop} {H : HostCallContract ir.version env sys} {i : Nat} (h : BrokeTo O ir plan H base sp ra fb i)
    (hO : ∀ {code vm t}, O code vm t → O' code vm t) : BrokeTo O' ir plan H base sp ra fb i := fun st m A hu => by
  obtain ⟨code, vm, h1, k, t, h2, h3, h4⟩ := h st m A hu
  exact ⟨code, vm, h1, k, t, h2, h3, hO h4⟩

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

/-- **Where the host stands between two guest steps in the text**: in the stepper again, at a block's label, or on its way to the
    guest's halt. -/
def Stands (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState)
    (m : ArmState × HostSide) : Prop :=
  W st m.1 ∨ (∃ i, AtBlock ir plan env base sp ra fb i st m.1) ∨
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m t ∧ O code vm t.1

/-- **What the cold stepper owes a program**: its underfunded blocks and, with `W` for the host in front of a word of the text, the way
    in from an indirect call, the way back into it from a callee, and one guest step. -/
structure ColdTo (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) : Prop where
  broke : ∀ i, i < plan.blocks.size → BrokeTo O ir plan H base sp ra fb i
  land  : ∀ {st : PackedIrState} {s : ArmState}, CallxLive ir plan → Landed ir plan env base sp ra fb st s → ∀ g, ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ W st t
  back  : ∀ {st : PackedIrState} {s : ArmState}, Resumed ir plan env base sp ra fb st s → ∀ g, ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb W st (t, g)
  text  : ∀ {st : PackedIrState} {s : ArmState}, Guest ir sys st (.of st.vm) → W st s →
    (∃ (st' : PackedIrState) (k : Nat) (t : ArmState), stepPackedIr ir sys st = .cont st' ∧ StepN (oracleMachine H) k (s, .of st.vm) (t, .of st'.vm) ∧
      (st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) ∧ Stands O ir plan H base sp ra fb W st' (t, .of st'.vm)) ∨
    ∃ (code : ExitCode) (vm : VmState) (k : Nat) (m' : ArmState × HostSide), stepPackedIr ir sys st = .halt code vm ∧ 1 ≤ k ∧ StepN (oracleMachine H) k (s, .of st.vm) m' ∧
      O code vm m'.1

abbrev Cold (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) : Prop := ColdTo (Observed env.ctx sp ra) ir plan H base sp ra fb W

/-- **What the C caller is to see at the end** (`O`), from what it can read. `Observed` itself is an instance, and so is
    `Observed` with the guest's final memory (`Arm64ProgramMem`). An `ok` comes from an `exit` in the outermost
    activation, compiled or in the stepper, and there the host still holds the guest's memory. -/
structure Ends (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base sp ra fb : BitVec 64) : Prop where
  observed : ∀ {code vm t}, O code vm t → Observed env.ctx sp ra code vm t
  failed   : ∀ {code vm t}, code ≠ .ok → Observed env.ctx sp ra code vm t → O code vm t
  other    : ∀ {st vm t}, stepPackedIr ir sys st = .halt .ok vm → 11 ≤ st.vm.regs.size → (AtExit ir st → 0 < st.vm.frames.size) →
               Observed env.ctx sp ra .ok vm t → O .ok vm t
  exit     : ∀ {st : PackedIrState} {L : X64HostOracle.HostLayout} {s t : ArmState}, EnvWf env → HostMem ir.version env L st.vm.mem fb.toNat s → Arm64FaultPath.EndKept env.ctx s.mem t →
               Observed env.ctx sp ra .ok { st.vm with cu := st.vm.cu - 1 } t → O .ok { st.vm with cu := st.vm.cu - 1 } t

theorem Ends.refl : Ends (Observed env.ctx sp ra) ir plan env sys base sp ra fb := ⟨id, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem Ends.halted (hO : Ends O ir plan env sys base sp ra fb) {st : PackedIrState} {code : ExitCode} {vm : VmState} {t : ArmState} (hs : stepPackedIr ir sys st = .halt code vm)
    (hz : 11 ≤ st.vm.regs.size) (hx : code = .ok → AtExit ir st → 0 < st.vm.frames.size) (ho : Observed env.ctx sp ra code vm t) : O code vm t := by
  by_cases e : code = .ok
  · subst e; exact hO.other hs hz (hx rfl) ho
  · exact hO.failed e ho

/-- Behind the last slot nothing ends with `ok`. -/
theorem past_not_ok {st : PackedIrState} {code : ExitCode} {vm : VmState} (h : ir.numSlots ≤ st.vm.pc) (hs : stepPackedIr ir sys st = .halt code vm) : code ≠ .ok := by
  rintro rfl
  unfold stepPackedIr at hs
  rw [ite_eq_left (show st.vm.pc ≥ ir.numSlots from h)] at hs
  split at hs <;> cases hs

/-- **The simulation relation.** -/
inductive Rel (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState) (m : ArmState × HostSide) : Prop
  /-- The C caller has just called the image. -/
  | start (vm : VmState) (hst : st = { vm := vm }) (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm)
      (hsp : r (.GPR 31#5) m.1 = sp) (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1)
  | block (i : Nat) (G : Guest ir sys st m.2) (h : AtBlock ir plan env base sp ra fb i st m.1)
  /-- In front of a slot. -/
  | slot (isl : Arm64Island) (i : Nat) (t : HotSt) (u : SlotSt) (n : Nat) (G : Guest ir sys st m.2) (h : At ir plan env base sp ra fb isl i t u st m.1 n)
  /-- In the stepper, in front of a word of the program's text. -/
  | text (G : Guest ir sys st m.2) (h : W st m.1)
  /-- The guest cannot pay: the host waits for its halt. -/
  | broke (code : ExitCode) (vm : VmState) (hd : Fated ir sys code vm st) (k : Nat) (t : ArmState × HostSide) (hk : 1 ≤ k)
      (run : StepN (oracleMachine H) k m t) (ho : O code vm t.1)

/-- One guest step matched by the host. -/
def Moves (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (W : PackedIrState → ArmState → Prop) (st : PackedIrState) (m : ArmState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : ArmState × HostSide), Took ir sys c st st' ∧ StepN (oracleMachine H) k m m' ∧ Rel O ir plan H base sp ra fb W st' m') ∨
  (∃ (code : ExitCode) (vm' : VmState) (k : Nat) (m' : ArmState × HostSide), stepPackedIr ir sys st = .halt code vm' ∧ 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧
    O code vm' m'.1)

variable {H : HostCallContract ir.version env sys} {W : PackedIrState → ArmState → Prop}

theorem Moves.trans {st : PackedIrState} {m m1 : ArmState × HostSide} {k : Nat} (h : StepN (oracleMachine H) k m m1) (h1 : Moves O ir plan H base sp ra fb W st m1) :
    Moves O ir plan H base sp ra fb W st m := by
  rcases h1 with ⟨c, st', k', m', h2, h3, h4⟩ | ⟨code, vm', k', m', h2, h3, h4, h5⟩
  · exact .inl ⟨c, st', _, m', h2, h.trans h3, h4⟩
  · exact .inr ⟨code, vm', _, m', h2, by omega, h.trans h4, h5⟩

theorem broke_moves {st : PackedIrState} {m t : ArmState × HostSide} {code : ExitCode} {vm : VmState} {k : Nat} (hd : Fated ir sys code vm st) (hk : 1 ≤ k)
    (run : StepN (oracleMachine H) k m t) (ho : O code vm t.1) : Moves O ir plan H base sp ra fb W st m := by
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

/-- **The guest's frame lies in its stack**, in a program that counts on it. -/
theorem Guest.framePos (X : Setting ir plan H base fb) {st : PackedIrState} {g : HostSide} (G : Guest ir sys st g) (hF : HasFrames ir) :
    X64OpSimMem.FramePos ir.cfg.stackFrameSize st := by
  obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
  exact X64ColdOoc.framePos_of_reach (X.cov.frames hF) X.sysWf.pcWf (fun _ _ _ h => X.sysWf.fp h) f1.regsWf f1.frames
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

theorem block_word (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) {isl : Arm64Island} {t : HotSt} (B : BlockAt ir plan isl i t)
    (hp : (isl, t) = pickAt ir plan i) : t.buf.bytes.size = 4 * blockWord ir plan i := by
  have hB := X.cov.fits.blocks
  have r := (inBlock_first X.cov hi B hp)
  have k : Grew t.buf (bodyHead plan i t).buf := by unfold bodyHead blockHead; infer_instance
  have g := (k.trans ((r.run.keeps 0).buf)).trans (grew_tail X.cov.plain isl hi t)
  exact word_of_offset B.al (by rw [small_id (by omega)]; exact B.here) (Nat.le_trans g.le B.ext.bytesPrefix.1) X.cov.fits.code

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
    refine .inr (.inr ⟨code, vm, .now hs, k, (t, m.2), ?_, stepN_oracle H m.2 hk, hO.failed (past_not_ok (Nat.le_of_eq he.symm) hs) (.of_haltRel hh)⟩)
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
  have I := inBlock_first X.cov hi B hq.symm
  have eL : lastAt ir plan i = blockSlots ir plan isl.islandId i t := by unfold lastAt; rw [hq]
  unfold behind at L
  rw [eL] at L
  generalize hu : blockSlots ir plan isl.islandId i t = u at L
  have gu : Grew (bodyHead plan i t).buf u.buf := by rw [← hu, (blockSlots_plain X.cov.plain isl.islandId hi t).1]; exact (I.run.keeps 0).buf
  have gt := grew_tail X.cov.plain isl hi t
  rw [← (blockSlots_plain X.cov.plain isl.islandId hi t).1, hu] at gt
  have ext := B.ext
  have small := Nat.lt_of_le_of_lt (Nat.le_trans gt.le ext.bytesPrefix.1) X.cov.fits.code
  have al := gu.al I.al
  have wfu := gu.wf small I.wf
  have hB := X.cov.fits.blocks
  have hz : u.buf.bytes.size = 4 * word u := by unfold word; omega
  have hbuf : (blockNext ir plan isl.islandId isl.endBlk i t).buf = islandJump ir plan (i + 1 == isl.endBlk) i u.buf := by rw [← hu]; rfl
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
  by_cases hlast : (i + 1 == isl.endBlk) = true
  · have ej : islandJump ir plan (i + 1 == isl.endBlk) i u.buf = emitBToTarget u.buf (pcToBlk ir plan plan.blocks[i]!.endPc.toNat) := by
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
  · have hin : i + 1 < isl.endBlk := by
      have := B.inside
      have : i + 1 ≠ isl.endBlk := fun e => hlast (beq_iff_eq.mpr e)
      omega
    have hj1 : i + 1 < plan.blocks.size := Nat.lt_of_lt_of_le hin B.stop
    have hbuf' : islandJump ir plan (i + 1 == isl.endBlk) i u.buf = u.buf := by unfold islandJump; exact ite_eq_right hlast
    have e := B.next hin
    rw [hbuf, hbuf'] at e
    have hw : u.buf.bytes.size = 4 * blockWord ir plan (i + 1) :=
      word_of_offset al (by rw [small_id (by omega)]; exact e) (by have := ext.bytesPrefix.1; rwa [hbuf'] at this) X.cov.fits.code
    -- the next planned block starts where this one ends
    have hs : plan.blocks[i + 1]!.startPc.toNat = plan.blocks[i]!.endPc.toNat := by
      obtain ⟨cfgS, -, hp⟩ := X.cov.plan_eq
      have dis : ∀ {a b : Nat}, a < b → b < plan.blocks.size → plan.blocks[a]!.endPc.toNat ≤ plan.blocks[b]!.startPc.toNat := fun h1 h2 => by
        subst hp; exact buildMachPlan_blocks_disjoint ir cfgS X.cov.wf.numSlots_lt h1 h2
      have h1 := dis (show i < i + 1 by omega) hj1
      have h2 := X.cov.bounds hj1
      rcases hl with h | ⟨hlt, hl⟩
      · omega
      · obtain ⟨j, hj, ej⟩ := reached_block X.cov.canon X.sysWf.pcWf (reach hlt) hlt hl
        rcases Nat.lt_trichotomy j (i + 1) with h | h | h
        · have h3 := X.cov.bounds hi
          have h4 := X.cov.bounds hj
          rcases Nat.lt_or_ge j i with h' | h'
          · have := dis h' hi; omega
          · have : j = i := by omega
            subst this; omega
        · subst h; omega
        · have := dis h hj; omega
    refine ⟨0, m.1, .zero _, .inr (.inl ⟨i + 1, hj1, by rw [hpc, hs], ?_⟩)⟩
    rw [show blockWord ir plan (i + 1) = word u by omega]
    exact L

/-- **Behind a slot**: in front of the next one, or on to the next block. -/
theorem after_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {isl : Arm64Island} {i n : Nat} {t : HotSt} {u : SlotSt} {st st' : PackedIrState} {s s' : ArmState} {g : HostSide}
    (A : At ir plan env base sp ra fb isl i t u st s n) (G : Guest ir sys st' g) (hpc : st'.vm.pc = u.pc + (ir.getSlot u.pc).slotSpan)
    (hcu : st.vm.cu.toInt - ((ir.getSlot u.pc).maxCu : Nat) ≤ st'.vm.cu.toInt) (L : Live ir plan env base sp ra fb st' n (word (after ir plan isl i u)) s') :
    ∃ k m', StepN (oracleMachine H) k (s', g) m' ∧ Rel O ir plan H base sp ra fb W st' m' := by
  have hok := X.cov.slots i A.blk.lt u.pc A.blk.strides A.lt
  have I := A.blk.next X.cov.fits A.lt hok
  obtain ⟨e1, e2, e3, e4⟩ := A.blk.after_buf A.lt
  obtain ⟨m1, m2, m3⟩ := hok.meta
  have hcost := I.cost
  have hrest := A.rest
  have hfund := A.fund
  rw [m1] at e3
  have hn : n = blockCuSum ir (after ir plan isl i u).pc plan.blocks[i]!.endPc.toNat := by
    have e4 : (after ir plan isl i u).cu = u.cu + (ir.getSlot u.pc).maxCu := e4
    omega
  -- the end of the block is one of the slot boundaries ahead
  have hle : (after ir plan isl i u).pc ≤ plan.blocks[i]!.endPc.toNat := by
    have tl := A.blk.strides.tail (X.cov.strides A.blk.lt) (Nat.le_of_lt A.lt)
    have hlt := A.lt
    generalize plan.blocks[i]!.endPc.toNat = e at tl hlt ⊢
    cases tl with
    | refl => omega
    | step r => rw [e3, ← m2]; exact r.le
  by_cases hlt : (after ir plan isl i u).pc < plan.blocks[i]!.endPc.toNat
  · have hmc := blockCuSum_of_lt ir hlt
    refine ⟨0, (s', g), .zero _, .slot isl i t _ (blockCuSum ir ((after ir plan isl i u).pc + (ir.getSlot (after ir plan isl i u).pc).slotStride) plan.blocks[i]!.endPc.toNat) G
      ⟨I, hlt, ?_, hpc.trans e3.symm, ?_, ?_⟩⟩
    · rw [show blockCuSum ir ((after ir plan isl i u).pc + (ir.getSlot (after ir plan isl i u).pc).slotStride) plan.blocks[i]!.endPc.toNat +
        (ir.getSlot (after ir plan isl i u).pc).maxCu = n by omega]
      exact L
    · omega
    · omega
  · have hend : (after ir plan isl i u).pc = plan.blocks[i]!.endPc.toNat := by omega
    have hz : n = 0 := by rw [hn, blockCuSum_of_ge ir (by omega)]
    subst hz
    obtain ⟨k, m', r, S⟩ := last_moves (W := W) X hO (m := (s', g)) A.blk.lt (fun _ => G.reach) ((hpc.trans e3.symm).trans hend) (by
      unfold behind
      rw [← I.last (by omega)]
      exact L)
    exact ⟨k, (m', g), r, S.rel G⟩

/-- **In front of a slot.** -/
theorem slot_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {isl : Arm64Island} {i n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {m : ArmState × HostSide}
    (G : Guest ir sys st m.2) (A : At ir plan env base sp ra fb isl i t u st m.1 n) : Moves O ir plan H base sp ra fb W st m := by
  have hok := X.cov.slots i A.blk.lt u.pc A.blk.strides A.lt
  have hbd := X.cov.leads A.blk.lt
  have hm := hok.meta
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
    exact .inr ⟨_, _, _, _, hs, pos run ho, run, hO.exit X.wf hm kept ho⟩
  have halts : ∀ {code : ExitCode} {vm : VmState} {k : Nat} {t' : ArmState} {g' : HostSide}, stepPackedIr ir sys st = .halt code vm →
      StepN (oracleMachine H) k m (t', g') → Observed env.ctx sp ra code vm t' → Moves O ir plan H base sp ra fb W st m := fun hs run ho =>
    .inr ⟨_, _, _, _, hs, pos run ho, run, hO.halted hs A.live.size (fun _ he => Nat.pos_of_ne_zero fun h0 => hex ⟨by
      unfold AtExit at he
      rw [A.live.cold, Bool.false_and, ite_eq_right (by decide), A.pc] at he
      exact he, h0⟩) ho⟩
  by_cases hsc : ∃ h, ir.getSlot u.pc = .callSyscall h
  · obtain ⟨hash, hop⟩ := hsc
    have em : (m.1, HostSide.of st.vm) = m := by rw [← G.side]
    have hend := (A.last X (by rw [hop]; rfl)).1
    rw [hop] at hend
    rcases A.syscall X hop with ⟨st', k, t', took, run, pc, stk, live⟩ | ⟨code, vm, k, t', g', hs, run, ho⟩
    · rw [em] at run
      have G' : Guest ir sys st' (.of st'.vm) := by
        obtain ⟨vm0, f1, f2, f3, f4, f5⟩ := G.from'
        rcases took with ⟨h, -⟩ | ⟨_, h, -⟩
        · exact ⟨.next G.reach h, rfl, vm0, f1, f2, .cont f3 h, stk.1.trans f4, stk.2.trans f5⟩
        · exact ⟨.span G.reach h, rfl, vm0, f1, f2, .contSpan f3 h, stk.1.trans f4, stk.2.trans f5⟩
      obtain ⟨k', m', r2, S⟩ := last_moves (W := W) X hO (m := (t', .of st'.vm)) A.blk.lt (fun _ => G'.reach) (by rw [pc, A.pc]; exact hend) live
      exact .inl ⟨_, _, _, (m', .of st'.vm), took, run.trans r2, S.rel G'⟩
    · rw [em] at run
      exact halts hs run ho
  have hns : ∀ h, ir.getSlot u.pc ≠ .callSyscall h := fun h e => hsc ⟨h, e⟩
  have G' : ∀ {c : Nat} {st' : PackedIrState}, ExtMemLayoutEq st.vm.mem st'.vm.mem → Took ir sys c st st' → Guest ir sys st' m.2 :=
    fun lay took => G.step hcu (A.num X) A.live.cold (by rw [A.pc]; exact hns) lay took
  have R := A.step X m.2 hok hns (fun r h => by
    have h' : ir.getSlot st.vm.pc = .callReg r := by rw [A.pc]; exact h
    exact ⟨(X.cov.callx (A.num X) h').1, Reach.runs_callReg X.sysWf.pcWf G.reach (A.num X) h' _⟩) (G.framePos X)
  cases R with
  | on hc took run lay pc cu live =>
    rw [A.pc] at hc live
    rw [Nat.add_sub_cancel] at live
    obtain ⟨k, m', r2, rel⟩ := after_moves (g := m.2) X hO A (G' lay took) pc (by omega) live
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
  | halt hs run ho => exact halts hs run ho

/-- The word of the out-of-compute stub of block `i`. -/
abbrev oocWord (ir : PackedIrProg) (plan : MachPlan) (t : HotSt) : Nat := wordOf (fin ir plan).2 t.offs.size.toUInt32

/-- **The header of block `i`** debits the block's cost, or goes to its out-of-compute stub. -/
theorem header (X : Setting ir plan H base fb) {isl : Arm64Island} {i : Nat} {t : HotSt} (hi : i < plan.blocks.size) (B : BlockAt ir plan isl i t)
    (hp : (isl, t) = pickAt ir plan i) {st : PackedIrState} {s : ArmState} (L : Live ir plan env base sp ra fb st 0 (blockWord ir plan i) s) :
    ∃ k s', StepN arm64HostMachine k s s' ∧ Live ir plan env base sp ra fb st plan.blocks[i]!.blockMaxCu.toNat
      (if st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat then oocWord ir plan t else word (bodyHead plan i t)) s' := by
  have hb := X.cov.bounds hi
  have I := inBlock_first X.cov hi B hp
  have g := ((I.run.keeps 0).buf).trans (grew_tail X.cov.plain isl hi t)
  have hw := block_word X hi B hp
  have R := X.cov.reloc
  have ext : CodeBufExtends (emitBlockHeaderToBuf t.buf plan.blocks[i]!.blockMaxCu t.offs.size.toUInt32) (fin ir plan).1 := by
    have := (g.ext (Nat.lt_of_le_of_lt B.ext.bytesPrefix.1 X.cov.fits.code)).trans B.ext
    unfold bodyHead blockHead at this
    dsimp only at this
    rwa [set_size] at this
  have hsz : (bodyHead plan i t).buf.bytes.size = t.buf.bytes.size + 4 * measureBlockHeaderWords plan.blocks[i]!.blockMaxCu := emitBlockHeaderToBuf_size _ _ _
  have pos : 0 < plan.blocks[i]!.blockMaxCu.toNat := by
    rw [X.cov.cost hi, blockCuSum_of_lt ir hb.1]
    have := (X.cov.slots i hi _ (.refl _) hb.1).meta.2.2
    omega
  have hword : word (bodyHead plan i t) = blockWord ir plan i + measureBlockHeaderWords plan.blocks[i]!.blockMaxCu := by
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

/-- **At a block's label.** -/
theorem block_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) {i : Nat} {st : PackedIrState}
    {m : ArmState × HostSide} (G : Guest ir sys st m.2) (A : AtBlock ir plan env base sp ra fb i st m.1) : Moves O ir plan H base sp ra fb W st m := by
  by_cases hu : st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat
  · obtain ⟨_, vm, hd, k, t, hk, run, ho⟩ := hcold.broke i A.lt st m A hu
    exact broke_moves hd hk run ho
  · have B := Arm64ProgramSim.Fits.pick X.cov.fits A.lt
    generalize hq : pickAt ir plan i = q at B
    obtain ⟨isl, t⟩ := q
    dsimp only at B
    obtain ⟨k, s', run, L⟩ := header X A.lt B hq.symm A.live
    rw [ite_eq_right hu] at L
    have I := inBlock_first X.cov A.lt B hq.symm
    have hb := X.cov.bounds A.lt
    have hc := X.cov.cost A.lt
    rw [blockCuSum_of_lt ir hb.1] at hc
    have hpc : (bodyHead plan i t).pc = plan.blocks[i]!.startPc.toNat := rfl
    have hcu : (bodyHead plan i t).cu = 0 := rfl
    refine Moves.trans (m1 := (s', m.2)) (stepN_oracle H m.2 run) (slot_moves X hO hcold (isl := isl) (i := i) (t := t) (u := bodyHead plan i t)
      (G := G) (n := blockCuSum ir (plan.blocks[i]!.startPc.toNat + (ir.getSlot plan.blocks[i]!.startPc.toNat).slotStride) plan.blocks[i]!.endPc.toNat) ⟨I, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hpc]; exact hb.1
    · rw [hpc, Nat.add_comm, ← hc]; exact L
    · rw [hpc]; exact A.pc
    · rw [hpc]; omega
    · rw [hpc, hcu]; omega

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
  | slot isl i t u n G h => exact slot_moves X hO hcold G h
  | text G h =>
    obtain ⟨s, g⟩ := m
    have G0 : Guest ir sys st g := G
    obtain rfl : g = .of st.vm := G0.side
    rcases hcold.text G0 h with ⟨st', k, t, hs, run, lay, w⟩ | ⟨code, vm, k, m', hs, hk, run, ho⟩
    · exact .inl ⟨1, _, _, _, .inl ⟨hs, rfl⟩, run, w.rel (G0.text hs lay)⟩
    · exact .inr ⟨_, _, _, _, hs, hk, run, ho⟩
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
  haltRel := fun code vm m => O code vm m.1
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rw [hs] at hh; cases hh
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rw [hs] at hh; cases hh
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rw [hs] at hh; cases hh; exact ⟨k, m', hk, run, ho⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases rel_moves X hO hcold h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rw [hs] at hh; cases hh

/-- **Whole runs.** A C call of a covered program's image returns to the C caller, who sees `O`, unless the
    guest's own fuel ran out first. -/
theorem covered_ends (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcold : ColdTo O ir plan H base sp ra fb W) (fuel : Nat) {vm vmF : VmState}
    {code : ExitCode} {m : ArmState × HostSide} (he : EntryState ir vm) (hz : 11 ≤ vm.regs.size) (hg : m.2 = .of vm) (hF : HasFrames ir → StackIn ir vm) (hsp : r (.GPR 31#5) m.1 = sp)
    (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧ StepN (oracleMachine H) k m m' ∧ O code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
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
#trjitt_verify_axioms coveredSim
#trjitt_verify_axioms covered_ends
#trjitt_verify_axioms covered_whole_run

end Trjitt.Backend.Arm64ProgramSim
