import Trjitt.Backend.X64HeadSpent

/-!
# Whole programs on x86-64

`programSim`: a `PackedSegmentSimSpec` for the image `compileX64` writes, over the host machine with its
syscall and store-fault callbacks, from the C call to the return to the C caller. It holds for `Covered`
programs: arithmetic, memory, branches, direct and indirect calls at any depth, syscalls and `exit`. An indirect call may go to
any slot: away from block starts the host runs the program's own text on the shared stepper (`Here.mid`).

A continuing match reaches a block head or a position in the shared stepper.
The host can wait there while the guest catches up.
The guest may have fewer units than the block costs, and the native code may notice that only blocks later. The block is therefore run by the guest with units enough
(`stood_run`), and `PPath.poorer_any` says what the guest itself does: the same, or it runs out on the way. Then the host comes back by itself (`spent_back`), without
a change to the two host return fields, and the C caller is told that the units ran out.

What the host does at a window item of a block is the parameter `Rides`, and on an edge into the next block's windows `EdgeLaws` (`Ways`). A syscall may move guest
memory, so the placement `a` of a state may differ from the one the program was entered with, in the region pointers only (`Moved`).
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64ProgramMem (HostReads)

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
open Trjitt.Backend.X64MeterCheck Trjitt.Backend.X64Emit.Meter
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
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs

section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## 1. Where the host stands -/

/-- What an edge out of a block means, in every placement of guest memory. -/
abbrev Edges : Type := X64Abi → Nat → VmState → Int → PackedIrState → State → Prop

variable {E : Edges}

/-- **Inside the program**, in placement `a`: in front of the head of a block, or in the program's text. -/
inductive Here (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (E : Edges) (vmE : VmState) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  | block (i : Nat) (S : Stood arch a ir plan (E a) i vmE 0 st s)
  /-- An indirect call went to a slot in the middle of a block, and the guest runs the program's text. -/
  | mid (hcr : CallxLive ir plan) (cold : st.coldMidBlock = true) (at_ : AtMid arch a ir plan vmE st s)

/-- **The simulation relation**, for a program entered in placement `a`. -/
inductive At (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Edges) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  /-- The C caller has just called the image. -/
  | start (vm : VmState) (hst : st = { vm := vm }) (he : EntryState ir vm) (hu : UnitsOk vm)
      (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
      (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
  /-- The guest is `n` units short of a state `st'` the host stands for. -/
  | run (a' : X64Abi) (vm0 vmE : VmState) (n : Nat) (st' : PackedIrState) (mv : Moved a a') (hwf : AbiWf a')
      (p : GPath ir sys n st st') (G : Guest ir plan fast sys vm0 vmE st' m.2) (hu : UnitsOk st'.vm) (h : Here arch a' ir plan E vmE st' m.1.1)
  | ends (h : Ends arch a ir H st m)

theorem Goes.fated {code : ExitCode} {vm : VmState} {c : Nat} {st st' : PackedIrState} (h : Goes ir sys c st st')
    (h' : Fated ir sys code vm st') : Fated ir sys code vm st := by
  obtain ⟨st1, n, t, p⟩ := h
  refine .later t ?_
  clear t
  induction p with
  | refl => exact h'
  | step t _ ih => exact .later t (ih h')

theorem _root_.Trjitt.Backend.X64BlockRun.GPath.trans {n n' : Nat} {st st' st'' : PackedIrState} (h : GPath ir sys n st st')
    (h' : GPath ir sys n' st' st'') : GPath ir sys (n' + n) st st'' := by
  induction h with
  | refl => exact h'
  | step t _ ih => rw [← Nat.add_assoc]; exact .step t (ih h')

theorem Goes.trans {c c' : Nat} {st st' st'' : PackedIrState} (h : Goes ir sys c st st') (h' : Goes ir sys c' st' st'') :
    Goes ir sys c st st'' := by
  obtain ⟨s1, n, t, p⟩ := h
  obtain ⟨s2, n', t', p'⟩ := h'
  exact ⟨s1, _, t, p.trans (.step t' p')⟩

/-- Guest steps matched by the host. -/
def Moves (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Edges) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (vm0 : VmState) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide) (a' : X64Abi) (vmE : VmState),
    Goes ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Moved a a' ∧ AbiWf a' ∧
    Guest ir plan fast sys vm0 vmE st' m'.2 ∧ UnitsOk st'.vm ∧ Here arch a' ir plan E vmE st' m'.1.1) ∨
  Ends arch a ir H st m

theorem Ends.trans {st : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k : Nat}
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Ends arch a ir H st m1) : Ends arch a ir H st m := by
  obtain ⟨code, vm, hd, k', t, h2, h3, h4⟩ := h1
  exact ⟨code, vm, hd, _, t, by omega, h.trans h3, h4⟩

theorem CallFrom.before {st st' : PackedIrState} {n : Nat} {vm : VmState}
    (h : CallFrom ir sys st' vm) (p : GPath ir sys n st st') : CallFrom ir sys st vm :=
  let ⟨_, last, q, e⟩ := h
  ⟨_, last, p.trans q, e⟩

theorem fated_path {code : ExitCode} {vm : VmState} {n : Nat} {st st' : PackedIrState} (p : GPath ir sys n st st') (h : Fated ir sys code vm st') : Fated ir sys code vm st := by
  induction p with
  | refl => exact h
  | step t _ ih => exact .later t (ih h)

/-- Prepending a guest path transports both the halt and its cause. -/
theorem Ends.path {st st' : PackedIrState} {m : X64Arch.MachineState × HostSide} {n : Nat}
    (p : GPath ir sys n st st') (h : Ends arch a ir H st' m) : Ends arch a ir H st m := by
  obtain ⟨code, vm, hf, k, t, pos, run, obs⟩ := h
  exact ⟨code, vm, fated_path p hf, k, t, pos, run, obs.map (fun e => e.before p)⟩

theorem Ends.before {st st' : PackedIrState} {m : X64Arch.MachineState × HostSide} {c : Nat}
    (p : Goes ir sys c st st') (h : Ends arch a ir H st' m) : Ends arch a ir H st m :=
  let ⟨_, _, first, rest⟩ := p
  Ends.path (.step first rest) h

theorem CallFrom.tail {st st' : PackedIrState} {c : Nat} {vm : VmState}
    (h : CallFrom ir sys st vm) (t : Took ir sys c st st') : CallFrom ir sys st' vm := by
  obtain ⟨_, last, p, e⟩ := h
  cases p with
  | refl =>
    have halt := e.2.2.1
    rcases t with ⟨t, _⟩ | ⟨_, t, _⟩ <;> rw [t] at halt <;> cases halt
  | step u p =>
    rcases t with ⟨t, _⟩ | ⟨_, t, _⟩ <;> rcases u with ⟨u, _⟩ | ⟨_, u, _⟩ <;>
      rw [t] at u
    · cases u; exact ⟨_, _, p, e⟩
    · cases u
    · cases u
    · rw [(PackedStepOutcome.contSpan.inj u).2.1]
      exact ⟨_, _, p, e⟩

theorem CallFrom.now {st : PackedIrState} {code : ExitCode} {vm : VmState}
    (h : CallFrom ir sys st vm) (halt : HaltsAt ir sys code vm st) : ExhaustingCall ir sys st vm := by
  obtain ⟨_, last, p, e⟩ := h
  cases p with
  | refl => exact e
  | step t _ =>
    rcases t with ⟨t, _⟩ | ⟨_, t, _⟩ <;> rcases halt with h | ⟨_, _, h⟩ <;> rw [t] at h <;> cases h

theorem ObservedWith.unmoved {P : Prop} {L : HostLayout} {code : ExitCode} {vm : VmState} {m : X64Arch.MachineState × HostSide}
    (h : ObservedWith (movedAbi a L) code vm m P) : ObservedWith a code vm m P :=
  ⟨⟨h.1.clean, h.1.exit, h.1.abort, h.1.cu, h.1.haltPc, h.1.r0⟩, fun e => ⟨⟨(h.2.1 e).1.size, (h.2.1 e).1.bytes, (h.2.1 e).1.fit, (h.2.1 e).1.accounts⟩, (h.2.1 e).2⟩, h.2.2⟩

theorem Ends.unmoved {L : HostLayout} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (h : Ends arch (movedAbi a L) ir (sys := sys) H st m) : Ends arch a ir H st m := by
  obtain ⟨code, vm, hd, k', t, h2, h3, h4⟩ := h
  exact ⟨code, vm, hd, k', t, h2, h3, h4.unmoved⟩

theorem Moves.trans {vm0 : VmState} {st : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k : Nat}
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast E H vm0 st m1) :
    Moves arch a ir plan fast E H vm0 st m := by
  rcases h1 with ⟨c, st', k', m', a', vmE, h2, h3, h4⟩ | h1
  · exact .inl ⟨c, st', _, m', a', vmE, h2, h.trans h3, h4⟩
  · exact .inr (h1.trans h)

theorem Moves.before {vm0 : VmState} {st st' : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k c : Nat}
    (hg : Goes ir sys c st st') (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast E H vm0 st' m1) :
    Moves arch a ir plan fast E H vm0 st m := by
  rcases h1 with ⟨c', st'', k', m', a', vmE, h2, h3, h4⟩ | hend
  · exact .inl ⟨c, st'', _, m', a', vmE, hg.trans h2, h.trans h3, h4⟩
  · exact .inr (Ends.trans h (Ends.before hg hend))

/-- The same with guest steps in front, or none. -/
theorem Moves.path {vm0 : VmState} {st st' : PackedIrState} {m m1 : X64Arch.MachineState × HostSide} {k n : Nat} (p : GPath ir sys n st st')
    (h : StepN (arch.oracleMachine H) k m m1) (h1 : Moves arch a ir plan fast E H vm0 st' m1) : Moves arch a ir plan fast E H vm0 st m := by
  cases p with
  | refl => exact Moves.trans h h1
  | step t p => exact Moves.before ⟨_, _, t, p⟩ h h1

/-! ## 2. The units of the guest -/

/-- **A step keeps the units in range.** -/
theorem took_units (X : Setting arch a ir plan fast H) {c : Nat} {st st' : PackedIrState} (h : Took ir sys c st st') (hu : UnitsOk st.vm) : UnitsOk st'.vm := by
  have hcu : ¬ st.vm.cu ≤ 0 := fun h0 => by
    have := stepPackedIr_cu_le_zero ir sys st h0
    rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at this; cases this)
  have hpos : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega
  have e1 : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := pred_toInt (by omega)
  have key : ∀ (op : IrOpView) (s : PackedIrState) (cn : Bool), s.vm = st.vm →
      (stepOpView ir sys op s cn = .cont st' ∧ c = 1) ∨ (∃ sv, stepOpView ir sys op s cn = .contSpan (c - 1) st' sv ∧ 1 < c) → UnitsOk st'.vm := by
    intro op s cn hs h
    by_cases hsys : ∃ x, op = .callSyscall x
    · obtain ⟨x, rfl⟩ := hsys
      simp only [stepOpView] at h
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> split at h <;> cases h
      rename_i vm' hx
      exact X.units hx ⟨by show 0 ≤ (s.vm.cu - 1).toInt; rw [hs]; omega, by show (s.vm.cu - 1).toInt < 2 ^ 62; rw [hs]; omega⟩
    · have k := op_poorer (s := s) (a := st.vm.cu) (b := 1024) ir sys op cn (fun x hx => hsys ⟨x, hx⟩) hpos (by decide)
      rw [show s.atCu st.vm.cu = s by rw [← hs]; rfl] at k
      generalize stepOpView ir sys op (s.atCu 1024) cn = o at k
      have dry : Dry s.vm (stepOpView ir sys op s cn) → False := fun ⟨v, h1, _⟩ => by
        rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> rcases h1 with h1 | ⟨_, _, h1⟩ <;> (rw [h] at h1; cases h1)
      cases o with
      | cont u =>
        rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (have k := k.2; rw [h] at k; cases k)
        exact ⟨by show 0 ≤ (st.vm.cu - 1).toInt; omega, by show (st.vm.cu - 1).toInt < 2 ^ 62; omega⟩
      | contSpan d u sv =>
        obtain ⟨-, -, -, k3, k4⟩ := k
        by_cases hd : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
        · obtain ⟨_, k⟩ := k3 hd
          rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at k; cases k)
          have := toInt_sub_nat hd
          exact ⟨by show 0 ≤ (st.vm.cu - Int64.ofInt _).toInt; omega, by show (st.vm.cu - Int64.ofInt _).toInt < 2 ^ 62; omega⟩
        · exact (dry (k4 (by omega))).elim
      | halt _ u => rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (have k := k.2; rw [h] at k; cases k)
      | haltSpan d _ u sv =>
        obtain ⟨-, -, k3, k4⟩ := k
        by_cases hd : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
        · obtain ⟨_, k⟩ := k3 hd
          rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (rw [h] at k; cases k)
        · exact (dry (k4 (by omega))).elim
  unfold Took stepPackedIr at h
  rw [ite_eq_right hcu] at h
  split at h
  · rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> cases h
  split at h
  · split at h
    · rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> cases h
    · split at h
      · exact key _ st true rfl h
      · rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> cases h
  · exact key _ { st with coldMidBlock := false } false rfl h

theorem gpath_units (X : Setting arch a ir plan fast H) {n : Nat} {st st' : PackedIrState} (p : GPath ir sys n st st') (hu : UnitsOk st.vm) : UnitsOk st'.vm := by
  induction p with
  | refl => exact hu
  | step t _ ih => exact ih (took_units X t hu)

theorem goes_units (X : Setting arch a ir plan fast H) {c : Nat} {st st' : PackedIrState} (h : Goes ir sys c st st') (hu : UnitsOk st.vm) : UnitsOk st'.vm := by
  obtain ⟨_, _, t, p⟩ := h
  exact gpath_units X p (took_units X t hu)

/-- A path of at least one step. -/
theorem PPath.goes {n : Nat} {st st' : PackedIrState} (p : PPath ir sys n st st') (hn : 1 ≤ n) : ∃ c, Goes ir sys c st st' := by
  cases p with
  | refl => omega
  | step _ _ t p => exact ⟨_, _, _, t, p.path⟩

/-- A path into a state that runs out. -/
theorem Spent.along {n : Nat} {st st' : PackedIrState} (p : PPath ir sys n st st') (h : Spent ir sys st') : Spent ir sys st := by
  induction p with
  | refl => exact h
  | step P _ t _ ih =>
    obtain ⟨h1, h2, -⟩ := Took.exact P t
    exact .later t (Took.side P (not_nonpos (by omega)) t) (ih h)

/-- A halt keeps the return data, unless a system call makes it. -/
theorem HaltsAt.side {code : ExitCode} {vm : VmState} {st : PackedIrState} (P : Plain ir st) (hcu : 0 < st.vm.cu.toInt) (h : HaltsAt ir sys code vm st) :
    HostSide.of vm = .of st.vm := by
  have k := stepOpView_haltSide ir sys (ir.getSlot st.vm.pc) { st with coldMidBlock := false } false P.quiet
  rw [← Arm64SliceSim.stepPackedIr_hot (sys := sys) (not_nonpos hcu) P.lt P.cold rfl] at k
  rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; exact k)

/-! ## 3. A block -/

/-- **What is assumed of window items and edges**, in one placement. -/
structure Ways (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Edges) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop where
  edge : EdgeLaws arch a ir plan fast (E a) H
  ride : ∀ i, i < plan.blocks.size → Rides arch a ir plan fast (E a) H i

/-- `Ways` in every placement a syscall may leave. -/
def WaysAll (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Edges) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop :=
  Ways arch a ir plan fast E H ∧ ∀ L : HostLayout, AbiWf (movedAbi a L) → Ways arch (movedAbi a L) ir plan fast E (H := H)

/-- **The guest runs out, and the host comes back with that.** -/
theorem spent_ends (X : Setting arch a ir plan fast H) {vmE : VmState} {off : Nat} {d : Int} {st s0 : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (hL : LiveIn arch a ir plan vmE off s0 d m.1.1) (hg : m.2 = .of st.vm) (hs : Spent ir sys st) (hb : Back H m) : Ends arch a ir H st m := by
  obtain ⟨vm, hf, hcu, hsd⟩ := hs
  obtain ⟨k, t, r, h1, w, hw, hh⟩ := hb
  exact ⟨.outOfCompute, vm, hf, k, t, live_steps X.abi X.room hL r hh, r, .failed (by decide) (fun _ => h1.trans (hg.trans hsd.symm)) (.of_ooc hh (hw.trans hcu.symm))⟩

theorem Stood.live {F : Nat → VmState → Int → PackedIrState → State → Prop} (EL : EdgeLaws arch a ir plan fast F H) {i : Nat} {vmE : VmState} {β : Int}
    {st : PackedIrState} {s : State} (h : Stood arch a ir plan F i vmE β st s) : ∃ off d, LiveIn arch a ir plan vmE off st d s := by
  rcases h.2.2.2 with ⟨h, -⟩ | ⟨_, -, h⟩
  · exact ⟨_, _, h⟩
  · exact EL.live h

theorem atCu_eq {st : PackedIrState} {c : Int64} {x : Int} (h : c.toInt = x) : st.atCu (Int64.ofInt x) = st.atCu c := by rw [← h, Int64.ofInt_toInt]

/-- **Behind the last slot**, a guest that has not run out. -/
theorem past_ends (X : Setting arch a ir plan fast H) {vmE : VmState} {β : Int} {st st1 : PackedIrState} {c : Int64} {m : X64Arch.MachineState × HostSide}
    (he : st1 = st.atCu c) (hβ : st.vm.cu.toInt - β = c.toInt) (hu : UnitsOk st1.vm) (hg : m.2 = .of st1.vm) (hpc : st.vm.pc = ir.numSlots)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st β m.1.1) : Ends arch a ir H st1 m := by
  subst he
  obtain ⟨h0, h2⟩ : 0 ≤ c.toInt ∧ c.toInt < 2 ^ 62 := hu
  obtain ⟨code, vm, k, t, h1, hk, r, hh⟩ := past_run (sys := sys) (H := H) X (by omega) hpc hL
  rw [ite_eq_left (by omega)] at hh
  rw [hβ, Int64.ofInt_toInt] at h1
  refine ⟨code, vm, .now (.now h1), k, (t, m.2), hk, r, .failed (stepPackedIr_past_not_ok (st := st.atCu c) (Nat.le_of_eq hpc.symm) h1) (fun hc => ?_) (.of_haltRel hh)⟩
  subst hc
  by_cases hz : (st.atCu c).vm.cu ≤ 0
  · rw [stepPackedIr_cu_le_zero ir sys _ hz] at h1; cases h1; exact hg
  · unfold stepPackedIr at h1
    rw [ite_eq_right hz, ite_eq_left (show (st.atCu c).vm.pc ≥ ir.numSlots from Nat.le_of_eq hpc.symm)] at h1
    cases h1

/-- What the C caller reads of a halt whose state the host reports up to registers. -/
theorem told_observed {code : ExitCode} {vm vm' : VmState} {x : Int} {t : State} (hx : 0 ≤ vm.cu.toInt - x) (h : X64ColdSim.Told a x code vm t) (ha : Alike code vm vm') :
    Observed a code { vm' with cu := Int64.ofInt (vm'.cu.toInt - x) } t := by
  unfold X64ColdSim.Told at h
  rw [ite_eq_left hx] at h
  have o := Observed.of_haltRel h
  obtain ⟨a1, a2, a3⟩ := ha
  exact ⟨o.clean, o.exit, o.abort, o.cu.trans (by show Int64.ofInt _ = Int64.ofInt _; rw [a2]), fun hc => (o.haltPc hc).trans (by show vm.pc.toUInt64 = vm'.pc.toUInt64; rw [a1]),
    fun hc => (o.r0 hc).trans (a3 hc).symm⟩

/-- **The guest without units in front of what its block ends with**: the host comes back. -/
theorem hand_back (X : Setting arch a ir plan fast H) (W : Ways arch a ir plan fast E H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    {s : EmitState} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) (hv : -2 ^ 28 ≤ st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β ≤ 0)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) : Back H m := by
  rcases hand_spent (E := E a) X hi h (by omega) G hL with hb | ⟨k, j, u, st', m', r, hs, u1, u2, G', S, -⟩
  · exact hb
  · exact (spent_back X W.edge W.ride (v := st.vm.cu.toInt - β - u) ⟨st', G', S, rfl⟩ (by omega) (by omega)).before r hs

/-- **A system call at the end of a block.** The host is behind the block, in the placement the callback left guest memory in. -/
theorem syscall_moves (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState}
    {s : EmitState} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) {hash : UInt32} (hop : ir.getSlot st.vm.pc = .callSyscall hash)
    (hu : UnitsOk st.vm) (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 m.1.1) :
    Moves arch a ir plan fast E H vm0 st m := by
  have hF := X.cov.fits
  obtain ⟨hi', hlt, hcu, -, hT, hwb, hext, hends⟩ := h.laid X hi
  have eMs : h.out = slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s := slotOut_memStart_eq (by rw [hop]; simp)
  have htr : Transfers ir (ir.getSlot st.vm.pc) := by rw [hop]; trivial
  have Bend := (X.meter.block i hi').end_ok
  dsimp only at Bend
  rw [hends, hop] at Bend
  have R := returns_behind hi h htr Bend.2
  have hcert := (calls_kept X hi h htr hlt G).1 (guestFrame st) Array.mem_push_self
  rw [eMs] at hext R
  obtain ⟨g1, g2⟩ := syscall_run (H := H) hF X.cfg_eq X.cov.wf (X.syscalls hlt hop) X.abi X.room X.img h.paid hop (X.sysWf.keeps) X.mem
    hcu hlt h.cold hT hwb hext (R.inside hF X.starts) hL
  obtain ⟨k, mt, r1, r2⟩ := g2 m.1.2
  have em : ((m.1.1, m.1.2), HostSide.of st.vm) = m := by rw [← G.side]
  rw [em] at r1
  cases hans : sys hash (syscallVm st) with
  | halt ec vm' =>
    rw [hans] at g1 r2
    exact .inr ⟨ec, _, .now (.now g1), k, mt, live_steps X.abi X.room hL r1 r2.2, r1, .of_haltRel r2.2, fun e => absurd e r2.1, fun e => .inr
      ⟨0, st, .refl _, hcu, hlt, e ▸ g1, hash, vm', by simp [h.cold, hop], e ▸ hans, rfl⟩⟩
  | cont vm' =>
    rw [hans] at g1 r2
    obtain ⟨q1, HL', q2, q3⟩ := r2
    have hk := (X.sysWf.keeps).cont (vm := syscallVm st) hL.1.1.2.1 hans
    have hst := X.sysWf.stack hans
    have hse := stack_of_live hL
    have hpc' : vm'.pc = st.vm.pc + 1 := hk.2.1
    have G' : Guest ir plan fast sys vm0 vm' { vm := vm' } mt.2 :=
      ⟨G.entry, G.cover, .cont G.reach g1, q1, fun hc => by rw [hk.2.2.1]; exact G.leaf hc,
        ⟨(hst.2.1.trans hse.1).trans G.stack.1, (hst.2.2.trans hse.2).trans G.stack.2⟩, fun hc => by rw [hk.2.2.1]; exact G.back hc,
        by rw [hk.2.2.1]; exact G.rets⟩
    have goes : Goes ir sys 1 st { vm := vm' } := Took.goes (.inl ⟨g1, rfl⟩)
    have hu' : UnitsOk vm' := goes_units X goes hu
    have X' := X.moved HL' q2
    rcases return_arrive (E := E (movedAbi a HL')) X' (st := { vm := vm' }) (ms := mt.1) (by show ReturnsTo ir plan vm'.pc _; rw [hpc']; exact R) G' (fun _ => rfl)
      (by show certsAt ir plan vm'.pc = []; rw [hpc']; exact hcert) q3 with ⟨j, k1, mu, s1, -, S⟩ | ⟨h9, k1, mu, s1, hL9⟩
    · exact .inl ⟨1, _, _, (mu, mt.2), movedAbi a HL', vm', goes, r1.trans (X64Arch.stepN_oracle_of_machine arch H mt.2 s1), .inr ⟨HL', rfl⟩, q2, G', hu', .block j S⟩
    · have W9 := past_ends (a := movedAbi a HL') (H := H) X' (st := { vm := vm' }) (st1 := { vm := vm' }) (c := vm'.cu) (β := 0) (m := (mu, mt.2)) rfl (Int.sub_zero _) hu' q1 h9 hL9
      exact .inr (Ends.unmoved (Ends.trans (r1.trans (X64Arch.stepN_oracle_of_machine arch H mt.2 s1)) (Ends.before goes W9)))

/-- **The guest with units in front of what its block ends with.** -/
theorem hand_moves (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState}
    {s : EmitState} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) (hu : UnitsOk st.vm)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 m.1.1) : Moves arch a ir plan fast E H vm0 st m := by
  by_cases hsys : ∃ x, ir.getSlot st.vm.pc = .callSyscall x
  · obtain ⟨x, hop⟩ := hsys
    exact syscall_moves X W hi h hop hu G hL
  have hf := h.funds
  have e1 : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := pred_toInt hf
  have ec : Int64.ofInt (st.vm.cu.toInt - 1 - 0) = st.vm.cu - 1 := by rw [Int.sub_zero, ← e1, Int64.ofInt_toInt]
  have P := hand_run (E := E a) (β := 0) X hi h (fun x hx => hsys ⟨x, hx⟩) (.inl rfl) (by omega) hu.2 G (by rw [Int.zero_add]; exact hL)
  cases P with
  | halts k code vm m' h1 run side same cost told =>
    unfold Tells at told
    rw [ite_eq_left (by omega), ec] at told
    have hh : HaltRel a code vm m'.1.1 := by rw [← cost] at told; exact told.1
    exact .inr ⟨code, vm, .now (.now h1), k, m', live_steps X.abi X.room hL run hh, run, .of_haltRel hh,
      fun e => ⟨told.2 e, side.trans (G.side.trans same.symm)⟩, fun _ => .inl (side.trans (G.side.trans same.symm))⟩
  | stood c k j u st' m' path run G' side cost S way => exact .inl ⟨c, st', k, m', a, vmE, path, run, .inl rfl, X.abi, G', goes_units X path hu, .block j S⟩
  | past c k u st' m' path run G' side cost pc live =>
    have hu' := goes_units X path hu
    have hend := past_ends (H := H) X (st := st') (st1 := st') (c := st'.vm.cu) (β := 0) rfl (Int.sub_zero _) hu' G'.side pc live
    exact .inr (Ends.trans run (Ends.before path hend))
  | spent c k st' m' path run side same short cost told =>
    obtain ⟨w, hw, hh⟩ := told
    have hz : st'.vm.cu = 0 := Int64.toInt_inj.mp (by rw [cost, e1, Int64.toInt_zero]; omega)
    refine .inr ⟨.outOfCompute, st'.vm, path.fated (.now (.now (stepPackedIr_cu_le_zero ir sys st' (by rw [hz]; decide)))), k, m',
      live_steps X.abi X.room hL run hh, run, .failed (by decide) (fun _ => side.trans (G.side.trans same.symm)) (.of_ooc hh (hw.trans hz.symm))⟩
  | mid k st' m' h1 run G' side cost hcr cold at_ =>
    have goes : Goes ir sys 1 st st' := Took.goes (.inl ⟨h1, rfl⟩)
    rw [ec, ← cost] at at_
    exact .inl ⟨1, st', k, m', a, vmE, goes, run, .inl rfl, X.abi, G', goes_units X goes hu, .mid hcr cold at_⟩

/-- From a block head, `Moves` gives progress to a later `Here` or an
    eventual halt. The continuation can be a block head or a mid-block target
    of an indirect call. It need not be the first head reached. -/
theorem stood_moves (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {i : Nat} {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hu : UnitsOk st.vm) (G : Guest ir plan fast sys vm0 vmE st m.2) (S : Stood arch a ir plan (E a) i vmE 0 st m.1.1) :
    Moves arch a ir plan fast E H vm0 st m := by
  have hi := S.1
  obtain ⟨-, c0, c27⟩ := X.cost_eq hi
  obtain ⟨h0, h2⟩ := hu
  obtain ⟨off, d, hL⟩ := S.live W.1.edge
  -- the guest that can pay for the block
  obtain ⟨c, hcv, hcc, hcm⟩ : ∃ c : Int64, st.vm.cu.toInt ≤ c.toInt ∧ (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ c.toInt ∧
      (c.toInt = st.vm.cu.toInt ∨ c.toInt = ((drvInp plan).block i).blockMaxCu.toNat) := by
    by_cases h : (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt
    · exact ⟨st.vm.cu, Int.le_refl _, h, .inl rfl⟩
    · have e : (Int64.ofInt (((drvInp plan).block i).blockMaxCu.toNat : Int)).toInt = ((drvInp plan).block i).blockMaxCu.toNat := Int64.toInt_ofInt_of_le (by omega) (by omega)
      exact ⟨Int64.ofInt (((drvInp plan).block i).blockMaxCu.toNat : Int), by omega, by omega, .inr e⟩
  have R := stood_run X W.1.edge (W.1.ride i hi) (vm0 := vm0) (β := c.toInt - st.vm.cu.toInt) (st := st.atCu c) ⟨by omega, by omega⟩
    (by show c.toInt < _; omega) (by show _ < c.toInt - _ - _; omega) hcc (G.recu c) (S.rebase W.1.edge c (by omega))
  rw [show (st.atCu c).vm.cu.toInt - (c.toInt - st.vm.cu.toInt) = st.vm.cu.toInt by show c.toInt - _ = _; omega] at R
  have out : Spent ir sys st → Back H m → Moves arch a ir plan fast E H vm0 st m := fun h1 h2 => .inr (spent_ends X hL G.side h1 h2)
  split at R
  · rename_i hf
    obtain ⟨k, m', r, hs, hh⟩ := R
    have hse := stack_of_live hL
    obtain ⟨HL, hI⟩ := hL.2.2
    exact .inr (spent_ends X hL G.side (head_spent X hi G S.2.1 S.2.2.1
      ⟨hI.mapped.flat_vaddr .stack (by decide), hse.1.trans G.stack.1, hse.2.trans G.stack.2⟩ h0 hf.2.2) ⟨k, m', r, hs, hh⟩)
  -- what a path of the richer guest means for this one
  have at' : ∀ {n : Nat} {st' : PackedIrState}, PPath ir sys n (st.atCu c) st' → st'.vm.cu.toInt = c.toInt - n := fun p => p.exact.1
  have sub : ∀ {n : Nat}, (n : Int) ≤ st.vm.cu.toInt → (st.vm.cu - Int64.ofInt (n : Int)).toInt = st.vm.cu.toInt - n := fun h => toInt_sub_nat h
  rcases R with O | ⟨n, k, st', m', s, cu, p, r, G', h', hL'⟩
  · cases out_went X hi O G.side with
    | stood n k j st' m' pos path run side G' S' fits leaf =>
      have e := at' path
      rcases path.poorer_any rfl h0 with ⟨h1, p⟩ | ⟨h1, hsp⟩
      · obtain ⟨c1, goes⟩ := p.goes pos
        exact .inl ⟨c1, _, k, m', a, vmE, goes, run, .inl rfl, X.abi, G'.recu _, goes_units X goes ⟨h0, h2⟩, .block j (S'.rebase W.1.edge _ (by rw [sub h1]; omega))⟩
      · have := path.exact.2 pos
        refine out hsp (Back.before run side (spent_back X W.1.edge W.1.ride (i := j) (v := st.vm.cu.toInt - n) ⟨st', G', ?_, rfl⟩ (by omega) (by omega)))
        rw [show st'.vm.cu.toInt - (st.vm.cu.toInt - (n : Int)) = c.toInt - st.vm.cu.toInt by omega]; exact S'
    | past n k st' m' pos path run side G' pc live =>
      have e := at' path
      rcases path.poorer_any rfl h0 with ⟨h1, p⟩ | ⟨h1, hsp⟩
      · have hend := past_ends (H := H) X (st := st') (c := st.vm.cu - Int64.ofInt (n : Int)) rfl (by rw [sub h1]; omega)
          (gpath_units X p.path ⟨h0, h2⟩) (by rw [G'.side]; rfl) pc live
        exact .inr (Ends.trans run (Ends.path p.path hend))
      · have := path.exact.2 pos
        obtain ⟨_, _, k', t, -, -, r, hh⟩ := past_run (sys := sys) (H := H) X (by omega) pc live
        rw [ite_eq_right (by omega)] at hh
        exact out hsp ⟨_, _, run.trans r, side, hh⟩
    | halts n k st' code vm vm' m' path P hh alike bad abort pos run side told =>
      have e := at' path
      have ecu : vm'.cu = vm.cu := alike.2.1
      rcases path.poorer_any rfl h0 with ⟨h1, p⟩ | ⟨h1, hsp⟩
      · have e1 := sub h1
        have P1 : Plain ir (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))) := ⟨P.lt, P.cold, P.quiet⟩
        by_cases hz : st.vm.cu.toInt - n = 0
        · -- no unit is left for the slot
          refine out (.along p (.of_zero (Int64.toInt_inj.mp (by show (st.vm.cu - Int64.ofInt (n : Int)).toInt = _; rw [e1, hz]; rfl)))) ⟨k, m', run, side, ?_⟩
          by_cases hz' : st'.vm.cu.toInt = 0
          · have k0 := stepPackedIr_cu_le_zero ir sys st' (by rw [Int64.le_iff_toInt_le, hz', Int64.toInt_zero]; exact Int.le_refl _)
            rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hh] at k0; cases k0)
            unfold X64ColdSim.Told at told
            rw [ite_eq_left (by rw [← ecu]; omega)] at told
            exact ⟨_, by show Int64.ofInt _ = 0; rw [← ecu, show st'.vm.cu.toInt - (c.toInt - st.vm.cu.toInt) = 0 by omega]; rfl, told⟩
          · have := HaltsAt.less_strict P hh (by have := path.exact.2; have := HaltsAt.less P hh; omega)
            exact .of_low told (by rw [← ecu]; omega)
        · have h1' : 0 < (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))).vm.cu.toInt := by show 0 < (st.vm.cu - Int64.ofInt (n : Int)).toInt; omega
          have hle : (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))).vm.cu.toInt ≤ st'.vm.cu.toInt := by show (st.vm.cu - Int64.ofInt (n : Int)).toInt ≤ _; omega
          have ed : st'.vm.cu.toInt - (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))).vm.cu.toInt = c.toInt - st.vm.cu.toInt := by
            show _ - (st.vm.cu - Int64.ofInt (n : Int)).toInt = _; omega
          rcases HaltsAt.poorer_any (b := st'.vm.cu) P1 h1' hle hh with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · rw [ed] at k1 k2
            exact .inr ⟨code, _, fated_path p.path (.now k2), k, m', pos, run, .failed bad (fun _ => by
              rw [side, G.side, ← p.side, ← HaltsAt.side P1 h1' k2]) (told_observed (by rw [← ecu]; exact k1) told alike)⟩
          · rw [ed] at k1
            exact out (.along p k2) ⟨k, m', run, side, .of_low told (by rw [← ecu]; exact k1)⟩
      · refine out hsp ⟨k, m', run, side, .of_low told ?_⟩
        have := HaltsAt.less P hh (by have := path.exact.2; omega)
        rw [← ecu]; omega
    | lost n k st' m' path P short pos run side told =>
      have e := at' path
      rcases path.poorer_any rfl h0 with ⟨h1, p⟩ | ⟨h1, hsp⟩
      · have e1 := sub h1
        have P1 : Plain ir (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))) := ⟨P.lt, P.cold, P.quiet⟩
        refine out (.along p (Short.spent_any (b := st'.vm.cu) P1 (by show 0 ≤ (st.vm.cu - Int64.ofInt (n : Int)).toInt; omega)
          (by show (st.vm.cu - Int64.ofInt (n : Int)).toInt ≤ _; omega) ?_)) ⟨k, m', run, side, told⟩
        rw [show st'.vm.cu.toInt - (st'.atCu (st.vm.cu - Int64.ofInt (n : Int))).vm.cu.toInt = c.toInt - st.vm.cu.toInt by
          show _ - (st.vm.cu - Int64.ofInt (n : Int)).toInt = _; omega]
        exact short
      · exact out hsp ⟨k, m', run, side, told⟩
  · have e := at' p
    have hf := h'.funds
    have hs : m'.2 = m.2 := by rw [G'.side, p.side]; exact G.side.symm
    rcases p.poorer_any rfl h0 with ⟨h1, p1⟩ | ⟨h1, hsp⟩
    · have e1 := sub h1
      by_cases hz : st.vm.cu.toInt - n = 0
      · exact out (.along p1 (.of_zero (Int64.toInt_inj.mp (by show (st.vm.cu - Int64.ofInt (n : Int)).toInt = _; rw [e1, hz]; rfl))))
          ((hand_back X W.1 hi h' (by omega) G' hL').before r hs)
      · refine Moves.path p1.path r (hand_moves X W hi (st := st'.atCu (st.vm.cu - Int64.ofInt (n : Int))) ⟨h'.way, h'.lt, h'.last, h'.op, h'.paid, h'.walk, h'.rest, h'.behind,
          h'.vals, h'.cold, by show 1 ≤ (st.vm.cu - Int64.ofInt (n : Int)).toInt; omega⟩ (gpath_units X p1.path ⟨h0, h2⟩) (G'.recu _) (live_recu hL' _ (by rw [e1]; omega)))
    · exact out hsp ((hand_back X W.1 hi h' (by omega) G' hL').before r hs)

/-! ## 4. In the program's text -/

theorem mid_rsp (hwf : AbiWf a) {vmE : VmState} {st : PackedIrState} {s : State} (h : AtMid arch a ir plan vmE st s) :
    s.cpu.gpr.get rsp ≠ a.callerRsp.add 8 := by
  obtain ⟨-, _, -, -, -, ⟨E, HL, HL', q, st0, rd, S, -, -, -, C⟩, -⟩ := h
  have h1 : s.cpu.gpr.get rsp = a.stackBase.add (q + 16 - 8) := C.regs.rsp
  have h2 := S.place.top
  have hs := hwf.stack_lt
  intro hx
  have e := congrArg BitVec.toNat (h1.symm.trans hx)
  unfold X64Abi.callerRsp at e
  rw [addr_add_toNat _ _ (by omega), addr_add_add, addr_add_toNat _ _ (by omega)] at e
  omega

/-- The stack region is where the placement has it, in the middle of a block too. -/
theorem mid_stack {vmE : VmState} {st : PackedIrState} {s : State} (h : AtMid arch a ir plan vmE st s) :
    st.vm.mem.stack.data.size = vmE.mem.stack.data.size ∧ st.vm.mem.stack.writable = vmE.mem.stack.writable := by
  obtain ⟨-, _, -, -, -, ⟨E, HL, HL', q, st0, rd, S, -, K, -, -⟩, -⟩ := h
  obtain ⟨_, _, _, g4, g5, _⟩ := S.inv.inv.gmem
  obtain ⟨-, l2, l3, -⟩ := K.layout.1
  exact ⟨l2.symm.trans g4, l3.symm.trans g5⟩

/-- A decoded instruction reporting exhaustion must be the syscall itself.
    The charged input and the reply belong to this step, with the original PC restored. -/
theorem text_ooc {i : Insn} {st : PackedIrState} {vm : VmState} (h : stepOpView ir sys (IrOpView.ofInsn i) st true = .halt .outOfCompute vm) :
    ∃ hash w, i = .callSyscall hash ∧ sys hash (syscallVm st) = .halt .outOfCompute w ∧
      vm = { w with pc := st.vm.pc } := by
  cases i with
  | callSyscall x =>
    simp only [IrOpView.ofInsn, stepOpView] at h
    split at h
    · cases h
    · rename_i hx; injection h with e ev; subst e; exact ⟨x, _, rfl, hx, ev.symm⟩
  | _ => simp only [IrOpView.ofInsn, stepOpView] at h; (repeat' split at h) <;> cases h

/-- An internal immediate call has a target PC, not a syscall hash. -/
theorem internal_call_not_syscall_ooc {target : Nat} {st : PackedIrState} {vm : VmState} :
    stepOpView ir sys (IrOpView.ofInsn (.callImm target)) st true ≠ .halt .outOfCompute vm := by
  intro halt
  obtain ⟨_, _, eq, _⟩ := text_ooc halt
  cases eq

#trjitt_verify_axioms internal_call_not_syscall_ooc

/-- **One guest step in the program's text**, matched. -/
theorem mid_moves (X : Setting arch a ir plan fast H) (hcr : CallxLive ir plan) {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hu : UnitsOk st.vm) (G : Guest ir plan fast sys vm0 vmE st m.2) (hc : st.coldMidBlock = true)
    (hA : AtMid arch a ir plan vmE st m.1.1) : Moves arch a ir plan fast E H vm0 st m := by
  have h := X.cov.fits
  have hne := mid_rsp X.abi hA
  have one : ∀ {k : Nat} {t : X64Arch.MachineState × HostSide} {code : ExitCode} {vm : VmState}, StepN (arch.oracleMachine H) k m t → HaltRel a code vm t.1.1 → 1 ≤ k :=
    fun r hh => by
      cases r with
      | zero => exact absurd hh.rsp hne
      | succ _ _ => omega
  by_cases hcu : st.vm.cu ≤ 0
  · obtain ⟨k, t, r, hh⟩ := of_execReach arch (mid_spent X hcr hcu hA) m.1.2
    obtain ⟨w, hw, hh⟩ := Told0.of_told hcu hh
    have hz : st.vm.cu = 0 := Int64.toInt_inj.mp (by
      have := Int64.le_iff_toInt_le.mp hcu; rw [Int64.toInt_zero] at this ⊢; have := hu.1; omega)
    have r := X64Arch.stepN_oracle_of_machine arch H m.2 r
    exact .inr ⟨.outOfCompute, st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st hcu)), k, (t, m.2), one r hh, r, .failed (by decide) (fun _ => G.side)
      (.of_ooc hh (hw.trans hz.symm))⟩
  have hin := hA.1
  obtain ⟨k, mt, r1, r2⟩ := mid_step_run h hcr X.cfg_eq X.cov.wf (X.cov.mid hcr) X.starts (X.stepper hcr) X.abi X.room X.img (fun _ => X.sysWf.keeps) X.mem
    (G.back hcr) (FrameSaves.kept_of_nearly X.cov.wf X.sysWf (nearly_of_reach G.entry G.reach)) hc hA m.1.2
  rw [show ((m.1.1, m.1.2), HostSide.of st.vm) = m by rw [← G.side]] at r1
  -- where the host stands for a guest that went on, in the placement it went on in
  have go : ∀ {b : X64Abi} {H' : HostCallContract ir.version arch.profile (oracleEnv b) sys} (_ : Setting arch b ir plan fast H') {vmE' : VmState}
      {st' : PackedIrState} {m0 : X64Arch.MachineState × HostSide} {k0 : Nat}, stepPackedIr ir sys st = .cont st' → TextStep ir plan st st' →
      Guest ir plan fast sys vm0 vmE' st' mt.2 → StepN (arch.oracleMachine H') k0 m0 mt →
      Lands arch b ir plan vmE' st' mt.1.1 → Moves arch b ir plan fast E H' vm0 st m0 ∨ (Told0 b mt.1.1 ∧ st'.vm.cu ≤ 0) := by
    intro b H' X' vmE' st' m0 k0 hs hts G' run hl
    have goes : Goes ir sys 1 st st' := Took.goes (.inl ⟨hs, rfl⟩)
    have hu' := goes_units X goes hu
    have on : ∀ {k1 : Nat} {mu : X64Arch.MachineState}, StepN arch.machine k1 mt.1 mu → StepN (arch.oracleMachine H') (k0 + k1) m0 (mu, mt.2) :=
      fun r => run.trans (X64Arch.stepN_oracle_of_machine arch H' mt.2 r)
    have past : ∀ {k1 : Nat} {mu : X64Arch.MachineState}, StepN arch.machine k1 mt.1 mu → st'.vm.pc = ir.numSlots →
        LiveIn arch b ir plan vmE' (finalAt ir plan (ir.numSlots + 9)) st' 0 mu.1 → Moves arch b ir plan fast E H' vm0 st m0 := fun {k1 mu} r h9 hL => by
      have hend := past_ends (H := H') X' (st := st') (st1 := st') (c := st'.vm.cu) (β := 0) (m := (mu, mt.2)) rfl (Int.sub_zero _) hu' G'.side h9 hL
      exact .inr (Ends.trans (on r) (Ends.before goes hend))
    rcases hl with hl | hl | ⟨e, R, hld, h0, hl⟩
    · exact .inl (.inl ⟨1, st', k0, mt, b, vmE', goes, run, .inl rfl, X'.abi, G', hu', .mid hcr (by rw [hts.cold, hl.1.2]; rfl) hl⟩)
    · rcases hl with ⟨h1, h2, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨j, k1, mu, s1, -, S⟩ := table_arrive (E := E b) X' hcr G' h1 h2 (by rw [hts.cold, h2]; rfl) h3
        exact .inl (.inl ⟨1, st', _, (mu, mt.2), b, vmE', goes, on s1, .inl rfl, X'.abi, G', hu', .block j S⟩)
      · have e9 : land ir plan (ir.numSlots + 9).toUInt32 = finalAt ir plan (ir.numSlots + 9) := land_fixed h (by decide)
        exact .inl (past (.zero _) (Nat.le_antisymm hts.le h1) (by rw [← e9]; exact h3))
      · exact .inr ⟨Told0.of_told h2 h3, h2⟩
    · rcases return_arrive (E := E b) X' R G' (fun hlt => by rw [hts.cold, hld hlt]; rfl) h0 hl with ⟨j, k1, mu, s1, -, S⟩ | ⟨h9, k1, mu, s1, hL9⟩
      · exact .inl (.inl ⟨1, st', _, (mu, mt.2), b, vmE', goes, on s1, .inl rfl, X'.abi, G', hu', .block j S⟩)
      · exact .inl (past s1 h9 hL9)
  revert r2
  cases hs : stepPackedIr ir sys st with
  | halt code vm =>
    rintro ⟨hh, hok⟩
    replace hh := hh.resolve_right fun hx => hcu hx.1
    refine .inr ⟨code, vm, .now (.now hs), k, mt, one r1 hh, r1, .of_haltRel hh, hok, fun hc0 => .inr ?_⟩
    subst hc0
    refine ⟨0, st, .refl _, hcu, hin.1, hs, ?_⟩
    unfold stepPackedIr at hs
    rw [ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hin.1), hc, hin.2] at hs
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hs
    split at hs
    · cases hs
    · rename_i ne
      split at hs
      · rename_i ins hdec
        obtain ⟨hash, w, eq, ans, ev⟩ := text_ooc hs
        refine ⟨hash, w, ?_, ans, ev⟩
        simp only [hc, hin.2, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact ⟨Bool.eq_false_iff.mpr ne, eq ▸ hdec⟩
      · cases hs
  | contSpan => exact fun hx => hx.elim
  | haltSpan => exact fun hx => hx.elim
  | cont st' =>
    rintro ⟨hg, hts, hf⟩
    have goes : Goes ir sys 1 st st' := Took.goes (.inl ⟨hs, rfl⟩)
    have hu' := goes_units X goes hu
    have leaf : plan.hasInternalCalls = false → st'.vm.frames = #[] := fun hx => by rw [X.regCalls hcr.1] at hx; cases hx
    -- back in the C caller, where the guest has no units left either
    have dry : ∀ {b : X64Abi}, Moved a b → Told0 b mt.1.1 → st'.vm.cu ≤ 0 → Moves arch a ir plan fast E H vm0 st m := fun {b} hb ⟨w, hw, hh⟩ h0 => by
      have hh : HaltRel a .outOfCompute w mt.1.1 := by
        rcases hb with rfl | ⟨L, rfl⟩
        · exact hh
        · exact ⟨hh.rip, hh.rsp, hh.rbx, hh.rbp, hh.r12, hh.r13, hh.r14, hh.r15, hh.regs, hh.cu, hh.exit, hh.haltPc⟩
      have hz : st'.vm.cu = 0 := Int64.toInt_inj.mp (by
        have := Int64.le_iff_toInt_le.mp h0; rw [Int64.toInt_zero] at this ⊢; have := hu'.1; omega)
      exact .inr ⟨.outOfCompute, st'.vm, goes.fated (.now (.now (stepPackedIr_cu_le_zero ir sys st' h0))), k, mt, one r1 hh, r1, .failed (by decide) (fun _ => hg)
        (.of_ooc hh (hw.trans hz.symm))⟩
    rcases hf with hf | ⟨hash, HL', hans, hwf', hf⟩
    · rcases go X hs hts ⟨G.entry, G.cover, .cont G.reach hs, hg, leaf, G.stack, fun _ => hts.back (G.back hcr),
        fun f hf => (hts.back (G.back hcr) f hf).2.2⟩ r1 hf with w | ⟨w1, w2⟩
      · exact w
      · exact dry (.inl rfl) w1 w2
    · have hst := X.sysWf.stack hans
      have hse := mid_stack hA
      have G' : Guest ir plan fast sys vm0 st'.vm st' mt.2 := ⟨G.entry, G.cover, .cont G.reach hs, hg, leaf,
        ⟨(hst.2.1.trans hse.1).trans G.stack.1, (hst.2.2.trans hse.2).trans G.stack.2⟩, fun _ => hts.back (G.back hcr),
        fun f hf => (hts.back (G.back hcr) f hf).2.2⟩
      rcases go (b := movedAbi a HL') (H' := H) (X.moved HL' hwf') hs hts G' r1 hf with (⟨c, st'', k', m', a', vmE', w1, w2, w3, w4⟩ | w) | ⟨w1, w2⟩
      · exact .inl ⟨c, st'', k', m', a', vmE', w1, w2, Moved.trans (.inr ⟨HL', rfl⟩) w3, w4⟩
      · exact .inr (Ends.unmoved w)
      · exact dry (.inr ⟨HL', rfl⟩) w1 w2

/-! ## 5. The C call -/

/-- From an ABI call, match guest progress to a `Here` state or a halt.
    This does not expose an intermediate `Stood` at the entry block. -/
theorem start_moves (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {vm : VmState} (he : EntryState ir vm) (hu : UnitsOk vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm)
    {m : X64Arch.MachineState × HostSide} (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1) :
    Moves arch a ir plan fast E H vm { vm := vm } m := by
  have h := X.cov.fits
  have hlt := X.cov.wf.entryLt
  have hl : hotLeader ir ir.entryPc := Reach.directView_keeps ir _ X.cov.wf.entryLead
  obtain ⟨i, hi, hs⟩ := reached_block X.cov.canon X.sysWf.pcWf (.entry he) (by show vm.pc < _; rw [he.pc]; exact hlt)
    (by show hotLeader ir vm.pc; rw [he.pc]; exact hl)
  replace hs : plan.blocks[i]!.startPc.toNat = ir.entryPc := hs.trans he.pc
  have hs' : ((drvInp plan).block i).startPc.toNat = ir.entryPc := by rw [← (X.start_eq hi).1]; exact hs
  have hent : plan.entryPc.toNat = ir.entryPc := X.cov.canon.toMachPlanWf.entryPc_eq
  have hsz : 0 < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; omega
  have eA : entryAt ir plan = finalAt ir plan plan.blocks[i]!.startPc.toNat := by
    rw [entryAt_block h X.starts hsz X.cov.front (by rw [hent]; exact hlt), hent, hs]
  have hin : entryAt ir plan < (compileX64 ir plan).code.size := by
    rw [eA, (X.start_eq hi).1]
    exact (compiled_block h X.starts (by rw [ofPlan_headers_size]; exact hi)).inside
  obtain ⟨k, t, run, hL⟩ := of_execReach arch (compiled_entry_live (ret := RetAt ir plan a.codeBase)
    (thunk := ThunkAt ir plan a.codeBase) h X.cov.entry X.cfg_eq C (fun _ => hin) he.regsWf he.frames) m.1.2
  have G : Guest ir plan fast sys vm vm { vm := vm } m.2 := ⟨he, hF, .refl, hg, fun _ => he.frames, ⟨rfl, rfl⟩,
    fun _ f hf => (by rw [show ({ vm := vm } : PackedIrState).vm.frames = #[] from he.frames] at hf; exact absurd hf (Array.not_mem_empty f)),
    fun f hf => (by rw [show ({ vm := vm } : PackedIrState).vm.frames = #[] from he.frames] at hf; exact absurd hf (Array.not_mem_empty f))⟩
  obtain ⟨k', t', run', hD, hK⟩ := X.to_door (ms := t) hi (he.pc.trans hs.symm) (by rw [← eA]; exact hL)
  have hphi := (X.meter.block i (by rw [ofPlan_headers_size]; exact hi)).entry_phi (.inr (by rw [start_header hi]; exact hs'))
  exact Moves.trans (m1 := (t', m.2)) ((X64Arch.stepN_oracle_of_machine arch H m.2 run).trans
    (X64Arch.stepN_oracle_of_machine arch H m.2 run')) (stood_moves X W hu G ⟨hi, he.pc.trans hs'.symm, rfl, .inl ⟨by
      rw [show (meterAt ir plan i).phi = 0 from hphi]; exact hD, hK⟩⟩)

/-- Every place the host waits at has a match for the guest's next step. -/
theorem here_moves (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {a' : X64Abi} {vm0 vmE : VmState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (mv : Moved a a') (hwf : AbiWf a') (G : Guest ir plan fast sys vm0 vmE st m.2) (hu : UnitsOk st.vm)
    (h : Here arch a' ir plan E vmE st m.1.1) : Moves arch a ir plan fast E H vm0 st m := by
  have key : ∀ {b : X64Abi} {H' : HostCallContract ir.version arch.profile (oracleEnv b) sys} (_ : Setting arch b ir plan fast H') (_ : WaysAll arch b ir plan fast E H'),
      Here arch b ir plan E vmE st m.1.1 → Moves arch b ir plan fast E H' vm0 st m := by
    intro b H' X' W' h
    cases h with
    | block i S => exact stood_moves X' W' hu G S
    | mid hcr cold at_ => exact mid_moves X' hcr hu G cold at_
  rcases mv with rfl | ⟨L, rfl⟩
  · exact key X W h
  · rcases key (X.moved L hwf) ⟨W.2 L hwf, fun L' h' => W.2 L' h'⟩ h with ⟨c, st', k', m', a', vmE', w1, w2, w3, w4⟩ | w
    · exact .inl ⟨c, st', k', m', a', vmE', w1, w2, Moved.trans (.inr ⟨L, rfl⟩) w3, w4⟩
    · exact .inr (Ends.unmoved w)

/-! ## 6. The simulation -/

theorem path_refl {st0 st : PackedIrState} (h : PackedUnitPath packedSemantics ir sys (fun _ => true) st0 st) : st = st0 := by
  cases h with
  | refl => rfl
  | snoc _ h _ => cases h

/-- What a match says about the guest's own step. -/
theorem moves_match (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : At arch a ir plan fast E H st m) :
    (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ At arch a ir plan fast E H st' m') ∨
    ∃ code vm' k m', HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      ObservedWith a code vm' m' (CallFrom ir sys st vm') := by
  have key : ∀ {vm0 : VmState}, Moves arch a ir plan fast E H vm0 st m →
      (∃ c st' k m', Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ At arch a ir plan fast E H st' m') ∨
      ∃ code vm' k m', HaltsAt ir sys code vm' st ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
        ObservedWith a code vm' m' (CallFrom ir sys st vm') := fun {vm0} hm => by
    rcases hm with ⟨c, st', k, m', a', vmE, ⟨st1, n, t, p⟩, w2, w3, w4, w5, wu, w6⟩ | ⟨code, vm, hd, k, t, hk, run, ho⟩
    · exact .inl ⟨c, st1, k, m', t, w2, .run a' vm0 vmE n st' w3 w4 p w5 wu w6⟩
    · cases hd with
      | now h => exact .inr ⟨_, _, k, t, h, hk, run, ho⟩
      | later h h' => exact .inl ⟨_, _, 0, m, h, .zero _, .ends ⟨code, vm, h', k, t, hk, run, ho.map (fun e => e.tail h)⟩⟩
  cases h with
  | start vm hst he hu hF hg C => subst hst; exact key (start_moves X W he hu hF hg C)
  | ends h => exact key (vm0 := st.vm) (.inr h)
  | run a' vm0 vmE n st' mv hwf p G hu h =>
    cases p with
    | refl => exact key (here_moves X W mv hwf G hu h)
    | step t p => exact .inl ⟨_, _, 0, m, t, .zero _, .run a' vm0 vmE _ st' mv hwf p G hu h⟩

/-- **The compiled image simulates a covered program**, from the C call on. `WaysAll` is what is left of the window
    items and the edges between windowed blocks. -/
def programSim (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) :
    PackedSegmentSimSpec (arch.oracleMachine H) packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := At arch a ir plan fast E H
  haltRel := fun code vm m => ObservedMem a sys code vm m
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rcases moves_match X W h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
      · rw [hs] at ht; cases ht
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_span := fun st0 m st st' d short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rcases moves_match X W h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, _, _, hh, -⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩
      · rw [hs] at ht; cases ht
      · rw [hs] at ht; cases ht; exact ⟨k, m', run, hA⟩
    · rcases hh with hh | ⟨_, _, hh⟩ <;> (rw [hs] at hh; cases hh)
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rcases moves_match X W h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho.forget⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rcases moves_match X W h with ⟨c, st1, k, m', ht, run, hA⟩ | ⟨_, _, k, m', hh, hk, run, ho⟩
    · rcases ht with ⟨ht, -⟩ | ⟨_, ht, -⟩ <;> (rw [hs] at ht; cases ht)
    · rcases hh with hh | ⟨_, _, hh⟩ <;> rw [hs] at hh <;> cases hh; exact ⟨k, m', hk, run, ho.forget⟩


end Sim
end Trjitt.Backend.X64ProgramSim

namespace Trjitt.Backend.X64Safe
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64ColdMacro (HaltsAt)
open Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64Arch (HostedState)
variable {ir : PackedIrProg} {sys : SyscallHandler} {M : HostMachine HostedState}

/-- A prefix of the paired execution. Each guest step is an actual
    continuation, paired with its segment of host steps. -/
inductive RunPrefix (M : HostMachine HostedState) (ir : PackedIrProg) (sys : SyscallHandler)
    (start : VmState) (initial : HostedState) : PackedIrState → HostedState → Prop where
  | startAt : RunPrefix M ir sys start initial { vm := start } initial
  | step {st m st' t k} : RunPrefix M ir sys start initial st m →
      (stepPackedIr ir sys st = .cont st' ∨ ∃ d short, stepPackedIr ir sys st = .contSpan d st' short) →
      StepN M k m t → RunPrefix M ir sys start initial st' t

/-- The last guest step issued the exhausting call. The host takes a
    positive number of steps from the matched state to this return. -/
def CallTrace (M : HostMachine HostedState) (ir : PackedIrProg) (sys : SyscallHandler)
    (start : VmState) (m t : HostedState) (vm : VmState) : Prop :=
  ∃ st u k, RunPrefix M ir sys start m st u ∧ 1 ≤ k ∧ StepN M k u t ∧ ExhaustingCall ir sys st vm

/-- Retain the paired prefix as the simulation advances. -/
def recording (S : PackedSegmentSimSpec M packedSemantics ir sys)
    (every : ∀ pc, S.endsUnit pc = true) (matchHalt : ∀ {st m code vm},
      S.entryRel st m → HaltsAt ir sys code vm st →
      ∃ k t, 1 ≤ k ∧ StepN M k m t ∧ S.haltRel code vm t ∧
        (code = .outOfCompute → t.2 = .of vm ∨ ExhaustingCall ir sys st vm))
    (start : VmState) (initial : HostedState) : PackedSegmentSimSpec M packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := fun st m => S.entryRel st m ∧ RunPrefix M ir sys start initial st m
  haltRel := fun code vm t => S.haltRel code vm t ∧ (code = .outOfCompute →
    t.2 = .of vm ∨ CallTrace M ir sys start initial t vm)
  step_valid := S.step_valid
  unit_cont := fun st0 m st st' h hv path _ hs => by
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl path ▸ hs
    obtain ⟨k, t, run, rel⟩ := S.unit_cont _ _ _ _ h.1 hv (.refl _) (every _) hs
    exact ⟨k, t, run, rel, .step h.2 (.inl hs) run⟩
  unit_span := fun st0 m st st' d short h hv path hs => by
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl path ▸ hs
    obtain ⟨k, t, run, rel⟩ := S.unit_span _ _ _ _ _ _ h.1 hv (.refl _) hs
    exact ⟨k, t, run, rel, .step h.2 (.inr ⟨d, short, hs⟩) run⟩
  unit_halt := fun st0 m st code vm h _ path hs => by
    have hs : stepPackedIr ir sys st0 = .halt code vm := path_refl path ▸ hs
    obtain ⟨k, t, hk, run, rel, obs⟩ := matchHalt h.1 (.now hs)
    exact ⟨k, t, hk, run, rel, fun e => (obs e).imp_right fun call => ⟨_, _, k, h.2, hk, run, call⟩⟩
  unit_haltSpan := fun st0 m st d code vm short h _ path hs => by
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm short := path_refl path ▸ hs
    obtain ⟨k, t, hk, run, rel, obs⟩ := matchHalt h.1 (.span d short hs)
    exact ⟨k, t, hk, run, rel, fun e => (obs e).imp_right fun call => ⟨_, _, k, h.2, hk, run, call⟩⟩

/-- The meter guard runs before dispatch, even for a handler that can
    itself report exhaustion. -/
theorem no_call_ooc (ir : PackedIrProg) (sys : SyscallHandler) (M : HostMachine HostedState)
    (v : VmState) (m t : HostedState) (vm : VmState) :
    ¬ CallTrace M ir sys { v with cu := 0 } m t vm := by
  rintro ⟨st, u, _, p, _, _, call⟩
  have stay : ∀ {q x}, RunPrefix M ir sys { v with cu := 0 } m q x → q.vm.cu = 0 := by
    intro q x h
    induction h with
    | startAt => rfl
    | @step q _ _ _ _ _ cont _ ih =>
      have halt := stepPackedIr_cu_le_zero ir sys q (by rw [ih]; decide)
      rcases cont with h | ⟨_, _, h⟩ <;> rw [h] at halt <;> cases halt
  exact call.1 (by rw [stay p]; decide)

end Trjitt.Backend.X64Safe

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.X64HostOracle (HostCallContract HostSide)
open Trjitt.Backend.X64Emit Trjitt.Backend.X64Adequacy Trjitt.Backend.X64EntryLive
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64WholeSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64ColdMacro (HaltsAt)
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

open Trjitt.Backend.X64Safe
variable {E : Edges}

/-- Retain the terminal dispatch until the paired prefix has been attached. -/
theorem program_match_halt (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H)
    {st : PackedIrState} {m : X64Arch.HostedState} {code : ExitCode} {vm : VmState}
    (h : (programSim X W).entryRel st m) (hs : HaltsAt ir sys code vm st) :
    ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧ (programSim X W).haltRel code vm t ∧
      (code = .outOfCompute → t.2 = .of vm ∨ ExhaustingCall ir sys st vm) := by
  rcases moves_match X W h with ⟨_, _, _, _, ht, _⟩ | ⟨ec, w, k, t, hh, hk, run, ho⟩
  · rcases ht with ⟨ht, _⟩ | ⟨_, ht, _⟩ <;> rcases hs with hs | ⟨_, _, hs⟩ <;>
      rw [ht] at hs <;> cases hs
  · have eq : code = ec ∧ vm = w := by
      rcases hh with hh | ⟨_, _, hh⟩ <;> rcases hs with hs | ⟨_, _, hs⟩ <;>
        rw [hs] at hh <;> cases hh <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨k, t, hk, run, ho.forget, fun e => (ho.2.2 e).imp_right fun c => c.now hs⟩

/-- The meter is exact. Abort requires nonzero status, other statuses are exact.
    The PC is exact outside exhaustion. Success also gives r0, memory and both
    return fields. On exhaustion those fields agree unless this paired run
    reaches the exhausting syscall. A model fuel cutoff can still preclude a return. -/
theorem program_run_mem (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) (fuel : Nat)
    {vm vmF : VmState} {code : ExitCode} {m : X64Arch.MachineState × HostSide} (he : EntryState ir vm) (hu : UnitsOk vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      ObservedWith a code vmF m' (CallTrace (arch.oracleMachine H) ir sys vm m m' vmF)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  (packedSegmentSim_whole_run
    (recording (programSim X W) (fun _ => rfl) (program_match_halt X W) vm m) fuel vm m
    ⟨At.start vm rfl he hu hF hg C, .startAt⟩ hrun).imp_left fun ⟨k, t, hk, run, obs, calls⟩ =>
      ⟨k, t, hk, run, obs.1, obs.2.1, calls⟩

/-- Starting empty still produces a real native return with both host fields
    preserved, even for a handler capable of exhausting the budget elsewhere. -/
theorem program_run_mem_zero (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H)
    {vm : VmState} {m : X64Arch.HostedState} (he : EntryState ir vm) (hu : UnitsOk vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (zero : vm.cu = 0) :
    ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧
      Observed a .outOfCompute vm t.1.1 ∧ t.2 = .of vm := by
  have dry : vm.cu ≤ 0 := by rw [zero]; decide
  rcases program_run_mem X W 1 he hu hF hg C (runState_cu_le_zero ir sys { vm := vm } dry 0) with
    ⟨k, t, hk, run, obs⟩ | cut
  · have skip : ¬ CallTrace (arch.oracleMachine H) ir sys vm m t vm := by
      have h := no_call_ooc ir sys (arch.oracleMachine H) vm m t vm
      rwa [show { vm with cu := 0 } = vm by rw [← zero]] at h
    exact ⟨k, t, hk, run, obs.1, (obs.2.2 rfl).resolve_right skip⟩
  · exact absurd dry cut.2

#trjitt_verify_axioms program_run_mem_zero

/-- A native return takes at least one step and matches the remaining units.
    The status is exact except for a syscall abort, when it must be nonzero.
    `Observed` checks the PC outside exhaustion and r0 on success. It omits
    memory agreement. A model fuel cutoff reported as exhaustion with positive
    units left requires no native return. -/
theorem program_whole_run (X : Setting arch a ir plan fast H) (W : WaysAll arch a ir plan fast E H) (fuel : Nat)
    {vm vmF : VmState} {code : ExitCode} {m : X64Arch.MachineState × HostSide} (he : EntryState ir vm) (hu : UnitsOk vm)
    (hF : fast = true → StackOk ir.version ir.cfg vm) (hg : m.2 = .of vm)
    (C : AbiCall arch.profile a (compileX64 ir plan).code ir.version ir.cfg vm m.1.1)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧ StepN (arch.oracleMachine H) k m m' ∧
      Observed a code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  (program_run_mem X W fuel he hu hF hg C hrun).imp_left fun ⟨k, m', h1, h2, h3⟩ => ⟨k, m', h1, h2, h3.1⟩

end Sim

#trjitt_verify_axioms stood_moves
#trjitt_verify_axioms start_moves
#trjitt_verify_axioms mid_moves
#trjitt_verify_axioms programSim
#trjitt_verify_axioms program_run_mem
#trjitt_verify_axioms program_whole_run

end Trjitt.Backend.X64ProgramSim
