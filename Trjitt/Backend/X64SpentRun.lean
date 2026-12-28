import Trjitt.Backend.X64HandOver
import Trjitt.Backend.X64HaltSide

/-!
# A run behind the end of the units comes back

`Went` describes exits from a block. `spent_back` gives a finite oracle run
returning out of compute with the same host return data and program ID.
These endpoint equalities leave intermediate host events unspecified.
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
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {E : Nat → VmState → Int → PackedIrState → State → Prop}

/-! ## 1. Out of a block -/

/-- **Where a way out of block `i` leads**: to the head of the next block, behind the program, or back to the C caller. -/
inductive Went (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) (vm0 vmE : VmState) (β : Int) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  | stood (n k j : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (pos : 1 ≤ n) (path : PPath ir sys n st st')
      (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (G : Guest ir plan fast sys vm0 vmE st' m'.2) (h : Stood arch a ir plan E j vmE β st' m'.1.1)
      (fits : Fits (drvInp plan).headers (drvMeter ir (drvInp plan)) i 0 (meterAt ir plan j))
      (leaf : (meterAt ir plan j).test = true ∨ (meterAt ir plan j).leaf = (meterAt ir plan i).leaf)
  | past (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (pos : 1 ≤ n) (path : PPath ir sys n st st')
      (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (G : Guest ir plan fast sys vm0 vmE st' m'.2) (pc : st'.vm.pc = ir.numSlots)
      (live : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st' β m'.1.1)
  | halts (n k : Nat) (st' : PackedIrState) (code : ExitCode) (vm vm' : VmState) (m' : X64Arch.MachineState × HostSide) (path : PPath ir sys n st st')
      (P : Plain ir st') (h : HaltsAt ir sys code vm' st') (alike : Alike code vm vm') (bad : code ≠ .ok) (abort : code ≠ .syscallAbort)
      (pos : 1 ≤ k) (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (told : X64ColdSim.Told a β code vm m'.1.1)
  | lost (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (path : PPath ir sys n st st') (P : Plain ir st') (short : Short ir sys β st')
      (pos : 1 ≤ k) (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (told : Told0 a m'.1.1)

theorem out_went (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (O : Out arch a ir plan fast E H i vm0 vmE β st m) (hg : m.2 = .of st.vm) : Went arch a ir plan fast E H i vm0 vmE β st m := by
  -- the plan's word on a block that such a way leads to
  have key : ∀ {tgt j : Nat}, Exits ir plan i tgt → j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = tgt →
      (meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β = -(meterAt ir plan j).phi + β ∧
      Fits (drvInp plan).headers (drvMeter ir (drvInp plan)) i 0 (meterAt ir plan j) ∧
      ((meterAt ir plan j).test = true ∨ (meterAt ir plan j).leaf = (meterAt ir plan i).leaf) := fun {tgt j} hw hj hs => by
    have E1 := (exits_edge X hi hw).1 j (by rw [ofPlan_headers_size]; exact hj) (by rw [start_header hj, hs])
    have h1 : (meterAt ir plan j).phi = _ := E1.1
    have hp : (meterAt ir plan i).paid = (meterAt ir plan i).charge - (meterAt ir plan i).phi := rfl
    refine ⟨by rw [h1, hp]; omega, ?_, E1.2.imp_right (·.2.2)⟩
    refine E1.2.imp_right fun h => ?_
    rw [(header_eq hi).2.2]
    exact h.1
  cases O with
  | goes tgt n k st' m' pos path run G pc cold way live =>
    have hs : m'.2 = m.2 := by rw [G.side, path.side, hg]
    have W := exits_edge X hi way
    have hb : (meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β =
        -((meterAt ir plan i).phi - (meterAt ir plan i).charge + ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int)) + β := by
      have hp : (meterAt ir plan i).paid = (meterAt ir plan i).charge - (meterAt ir plan i).phi := rfl
      omega
    rw [hb] at live
    rcases label_arrive (E := E) X G pc (fun _ => cold) (exits_land X hi way)
      ⟨fun j hj h => (W.1 j (by rw [ofPlan_headers_size]; exact hj) (by rw [start_header hj]; exact h)).1,
        fun h => W.2 fun j hj he => h j (by rwa [ofPlan_headers_size] at hj) (by rw [← start_header (by rwa [ofPlan_headers_size] at hj)]; exact he)⟩ live with
      ⟨j, k', mt, r, hj, S⟩ | ⟨h9, hL⟩
    · obtain ⟨-, k2, k3⟩ := key way S.1 hj
      exact .stood n _ j st' (mt, m'.2) pos path (run.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 r)) hs G S k2 k3
    · exact .past n k st' m' pos path run hs G (pc.trans h9) hL
  | next n k st' m' lt pos path run G pc cold way live certs =>
    have hs : m'.2 = m.2 := by rw [G.side, path.side, hg]
    have e : plan.blocks[i + 1]!.startPc.toNat = ((drvInp plan).block (i + 1)).startPc.toNat := by rw [(X.start_eq lt).1]
    obtain ⟨k1, k2, k3⟩ := key way lt e.symm
    exact .stood n k (i + 1) st' m' pos path run hs G ⟨lt, pc.trans e, cold, .inl ⟨by rw [← k1]; exact live, certs⟩⟩ k2 k3
  | edge n k st' m' lt pos path run G pc cold way h =>
    have hs : m'.2 = m.2 := by rw [G.side, path.side, hg]
    have e : plan.blocks[i + 1]!.startPc.toNat = ((drvInp plan).block (i + 1)).startPc.toNat := by rw [(X.start_eq lt).1]
    obtain ⟨-, k2, k3⟩ := key way lt e.symm
    exact .stood n k (i + 1) st' m' pos path run hs G ⟨lt, pc.trans e, cold, .inr ⟨i, rfl, h⟩⟩ k2 k3
  | halts n k st' code vm vm' m' path P h alike bad abort pos run side told => exact .halts n k st' code vm vm' m' path P h alike bad abort pos run side told
  | lost n k st' m' path P short pos run side told => obtain ⟨vm, told⟩ := told; exact .lost n k st' m' path P short pos run side (.of told)

/-- **Behind the last slot**, for a guest whose units may have ended. -/
theorem past_run (X : Setting arch a ir plan fast H) {vmE : VmState} {β : Int} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (hv : -2 ^ 62 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β < 2 ^ 62) (hpc : st.vm.pc = ir.numSlots)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st β m.1.1) :
    ∃ code vm k t, stepPackedIr ir sys (st.atCu (Int64.ofInt (st.vm.cu.toInt - β))) = .halt code vm ∧ 1 ≤ k ∧ StepN (arch.oracleMachine H) k m (t, m.2) ∧
      if 0 ≤ st.vm.cu.toInt - β then HaltRel a code vm t.1 else Told0 a t.1 := by
  have e : (Int64.ofInt (st.vm.cu.toInt - β)).toInt = st.vm.cu.toInt - β := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hL0 := live_recu (y := 0) hL (Int64.ofInt (st.vm.cu.toInt - β)) (by rw [e]; omega)
  obtain ⟨code, vm, h1, h2⟩ := overrun_run (sys := sys) (st := st.atCu (Int64.ofInt (st.vm.cu.toInt - β))) X.cov.fits X.cov.wf.numSlots_lt X.abi X.room X.img hpc (by
    show -2 ^ 62 < (Int64.ofInt (st.vm.cu.toInt - β)).toInt ∧ (Int64.ofInt (st.vm.cu.toInt - β)).toInt < 2 ^ 62; rw [e]; exact hv) hL0
  obtain ⟨k, t, r, h⟩ := of_execReach arch h2 m.1.2
  have r := X64Arch.stepN_oracle_of_machine arch H m.2 r
  rw [show (st.atCu (Int64.ofInt (st.vm.cu.toInt - β))).vm.cu.toInt = _ from e] at h
  refine ⟨code, vm, k, t, h1, ?_, r, ?_⟩
  · split at h <;> exact live_steps X.abi X.room hL r h
  · split at h <;> rename_i hx
    · rw [ite_eq_left hx]; exact h
    · rw [ite_eq_right hx]; exact .of h

/-! ## 2. Without units -/

/-- The host comes back to the C caller, who is told that the units ran out. The host's side stays as it is. -/
def Back {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ k t, StepN (arch.oracleMachine H) k m t ∧ t.2 = m.2 ∧ Told0 a t.1.1

theorem Back.before {m m1 : X64Arch.MachineState × HostSide} {k : Nat} (r : StepN (arch.oracleMachine H) k m m1) (hs : m1.2 = m.2) (h : Back H m1) : Back H m := by
  obtain ⟨k', t, r', h1, h2⟩ := h
  exact ⟨_, t, r.trans r', h1.trans hs, h2⟩

/-- A halt takes a unit. -/
theorem HaltsAt.less_strict {code : ExitCode} {vm : VmState} {st : PackedIrState} (P : Plain ir st) (h : HaltsAt ir sys code vm st) (hv : 0 < st.vm.cu.toInt) :
    vm.cu.toInt < st.vm.cu.toInt := by
  have k := step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv (by decide)
  have dry : Dry st.vm (stepPackedIr ir sys st) → vm.cu.toInt < st.vm.cu.toInt := fun ⟨v, h1, h2, _⟩ => by
    have e : v = vm := by
      rcases h with h | ⟨_, _, h⟩ <;> rcases h1 with h1 | ⟨_, _, h1⟩ <;> (rw [h] at h1; cases h1) <;> rfl
    rw [← e, h2]; exact hv
  generalize stepPackedIr ir sys (st.atCu 1024) = o at k
  cases o with
  | cont u => rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k.2)
  | contSpan d u sv =>
    obtain ⟨-, -, -, j3, j4⟩ := k
    by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨_, j⟩ := j3 ha; rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at j; cases j)
    · exact dry (j4 (by omega))
  | halt c u =>
    rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k.2)
    have e : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := pred_toInt (by omega)
    show (st.vm.cu - 1).toInt < _
    omega
  | haltSpan d c u sv =>
    obtain ⟨-, -, j3, j4⟩ := k
    by_cases ha : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨_, j⟩ := j3 ha
      rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at j; cases j)
      have := toInt_sub_nat ha
      show (st.vm.cu - Int64.ofInt ((d + 1 : Nat) : Int)).toInt < _
      omega
    · exact dry (j4 (by omega))

/-- A halt leaves no more units than there were. -/
theorem HaltsAt.less {code : ExitCode} {vm : VmState} {st : PackedIrState} (P : Plain ir st) (h : HaltsAt ir sys code vm st) (hv : 0 ≤ st.vm.cu.toInt) :
    vm.cu.toInt ≤ st.vm.cu.toInt := by
  by_cases hz : st.vm.cu.toInt = 0
  · have k := stepPackedIr_cu_le_zero ir sys st (by rw [Int64.le_iff_toInt_le, hz, Int64.toInt_zero]; exact Int.le_refl _)
    rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at k; cases k)
    exact Int.le_refl _
  exact Int.le_of_lt (HaltsAt.less_strict P h (by omega))

/-- What the C caller is told when the meter has gone below nothing. -/
theorem Told0.of_low {β : Int} {code : ExitCode} {vm : VmState} {t : State} (h : X64ColdSim.Told a β code vm t) (hl : vm.cu.toInt - β < 0) : Told0 a t := by
  unfold X64ColdSim.Told at h
  rw [ite_eq_right (by omega)] at h
  exact .of h

theorem Tells.low {code : ExitCode} {vm : VmState} {v : Int} {t : State} (h : Tells a code vm v t) (hl : v < 0) : Told0 a t := by
  unfold Tells at h; rw [ite_eq_right (by omega)] at h; exact h

/-- With a nonpositive adjusted balance at the final slot, the host
    returns through `Back` or reaches `Stood` with a bounded positive debit.
    Both runs preserve `HostSide` at the endpoint. They do not count calls. -/
theorem hand_spent (X : Setting arch a ir plan fast H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    {s : EmitState} {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) (hv : -2 ^ 62 + 2 ^ 12 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β ≤ 0)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) :
    Back H m ∨ ∃ (k j u : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide), StepN (arch.oracleMachine H) k m m' ∧ m'.2 = m.2 ∧ 1 ≤ u ∧ u ≤ 1024 ∧
      Guest ir plan fast sys vm0 vmE st' m'.2 ∧ Stood arch a ir plan E j vmE (st'.vm.cu.toInt - (st.vm.cu.toInt - β - u)) st' m'.1.1 ∧
      ∀ n, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → Way (drvInp plan).headers (drvMeter ir (drvInp plan)) i (sites ir plan st.vm.frames) j
        (sites ir plan st'.vm.frames) (n + u) := by
  obtain ⟨hi', hlt, hcu, -, hT, hwb, hext, -⟩ := h.laid X hi
  by_cases hsys : ∃ x, ir.getSlot st.vm.pc = .callSyscall x
  · obtain ⟨x, hop⟩ := hsys
    have eMs : h.out = slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s := slotOut_memStart_eq (by rw [hop]; simp)
    rw [eMs] at hext
    obtain ⟨k, t, r, hh⟩ := of_execReach arch (syscall_lost_run X.cov.fits X.cov.wf (X.syscalls hlt hop) X.abi X.room X.img h.paid hop (by omega) hT hwb hext hL) m.1.2
    exact .inl ⟨k, (t, m.2), X64Arch.stepN_oracle_of_machine arch H m.2 r, rfl, .of hh⟩
  -- the guest with units for anything the block may end with
  have big : ((2 ^ 40 : Nat) : Int) = (Int64.ofInt ((2 ^ 40 : Nat) : Int)).toInt := by decide
  let c := Int64.ofInt ((2 ^ 40 : Nat) : Int)
  let γ : Int := c.toInt - (st.vm.cu.toInt - β)
  have hL' : LiveIn arch a ir plan vmE (offAt ir plan s) (st.atCu c) (γ + 1) m.1.1 := live_recu hL c (by show _ = c.toInt - (c.toInt - (st.vm.cu.toInt - β) + 1); omega)
  have h' : HandAt ir plan i cu s (st.atCu c) := ⟨h.way, h.lt, h.last, h.op, h.paid, h.walk, h.rest, h.behind, h.vals, h.cold, by show 1 ≤ c.toInt; decide⟩
  have hc : c.toInt = 2 ^ 40 := by decide
  have eγ : (st.atCu c).vm.cu.toInt - 1 - γ = st.vm.cu.toInt - β - 1 := by show c.toInt - 1 - (c.toInt - (st.vm.cu.toInt - β)) = _; omega
  have W := hand_run (E := E) X hi h' (fun x hx => hsys ⟨x, hx⟩) (.inr (by show 1024 ≤ c.toInt; omega)) (by rw [eγ]; omega) (by show c.toInt < 2 ^ 62; omega) (G.recu c) hL'
  have at' : ∀ {u : Nat} {st' : PackedIrState}, u ≤ 1024 → st'.vm.cu = (st.atCu c).vm.cu - Int64.ofInt (u : Int) → st'.vm.cu.toInt = c.toInt - u := fun hu e => by
    rw [e]; exact toInt_sub_nat (a := c) (by omega)
  cases W with
  | halts k code vm m' h1 run side same _ told => exact .inl ⟨k, m', run, side, Tells.low told (by rw [eγ]; omega)⟩
  | stood cc k j u st' m' path run G' side cost S way =>
    refine .inr ⟨k, j, u, st', m', run, side, cost.1, cost.2.1, G', ?_, way⟩
    have e := at' cost.2.1 cost.2.2
    rw [show st'.vm.cu.toInt - (st.vm.cu.toInt - β - u) = γ by rw [e]; show _ = c.toInt - (st.vm.cu.toInt - β); omega]
    exact S
  | past cc k u st' m' path run G' side cost pc live =>
    have e := at' cost.2.1 cost.2.2
    have e2 : st'.vm.cu.toInt - γ = st.vm.cu.toInt - β - u := by rw [e]; show c.toInt - (u : Int) - (c.toInt - (st.vm.cu.toInt - β)) = _; omega
    obtain ⟨_, _, k', t, -, -, r, hh⟩ := past_run (sys := sys) (H := H) X (by rw [e2]; have := cost.1; have := cost.2.1; omega) pc live
    rw [e2, ite_eq_right (by have := cost.1; omega)] at hh
    exact .inl ⟨_, _, run.trans r, side, hh⟩
  | spent cc k st' m' path run side same short cost told => exact .inl ⟨k, m', run, side, told⟩
  | mid k st' m' h1 run G' side cost hcr cold at_ =>
    rw [eγ] at at_
    have hle : (st'.atCu (Int64.ofInt (st.vm.cu.toInt - β - 1))).vm.cu ≤ 0 := by
      show Int64.ofInt (st.vm.cu.toInt - β - 1) ≤ 0
      rw [Int64.le_iff_toInt_le, Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_zero]; omega
    obtain ⟨k', t, r, hh⟩ := of_execReach arch (mid_spent X hcr hle at_) m'.1.2
    exact .inl ⟨_, (t, m'.2), run.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 r), side, .of_told hle hh⟩

/-- In front of the head of block `i` with `v` units, less than none, and pending calls that return to `rs`. -/
def SpentAt (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop) (sys : SyscallHandler)
    (vm0 vmE : VmState) (i : Nat) (v : Int) (rs : List Meter.At) (m : X64Arch.MachineState × HostSide) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ st, Guest ir plan fast sys vm0 vmE st m.2 ∧ Stood arch a ir plan E i vmE (st.vm.cu.toInt - v) st m.1.1 ∧ rs = sites ir plan st.vm.frames

/-- The guest that can pay for block `i`, with the same meter. -/
theorem SpentAt.fund (X : Setting arch a ir plan fast H) (EL : EdgeLaws arch a ir plan fast E H) {vm0 vmE : VmState} {i : Nat} {v : Int} {rs : List Meter.At}
    {m : X64Arch.MachineState × HostSide} (h : SpentAt arch a ir plan fast E sys vm0 vmE i v rs m) :
    ∃ st, i < plan.blocks.size ∧ Guest ir plan fast sys vm0 vmE st m.2 ∧ st.vm.cu.toInt = ((drvInp plan).block i).blockMaxCu.toNat ∧
      Stood arch a ir plan E i vmE (((drvInp plan).block i).blockMaxCu.toNat - v) st m.1.1 ∧ rs = sites ir plan st.vm.frames := by
  obtain ⟨st, G, S, hr⟩ := h
  have hi := S.1
  have hc := (X.cost_eq hi).2.2
  have e : (Int64.ofInt ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int)).toInt = ((drvInp plan).block i).blockMaxCu.toNat :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  exact ⟨st.atCu (Int64.ofInt ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int)), hi, G.recu _, e, S.rebase EL _ (by rw [e]; omega), hr⟩

/-- The units up to the first fault are among those the block costs. -/
theorem sure_le (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) : ((meterAt ir plan i).sure : Int) ≤ ((drvInp plan).block i).blockMaxCu.toNat := by
  have B := X.meter.block i (by rw [ofPlan_headers_size]; exact hi)
  obtain ⟨h1, h2, h3⟩ := header_eq (plan := plan) hi
  have k := scan_sure_le (ir := ir) (endPc := ((drvInp plan).block i).endPc.toNat) (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
    ((drvInp plan).block i).startPc.toNat 0 (X.strides hi).2
  obtain ⟨-, -, -, h4⟩ := X.layout hi
  have e : (meterAt ir plan i).sure = (scan ir ((drvInp plan).block i).endPc.toNat (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
      ((drvInp plan).block i).startPc.toNat 0 none).2 := by
    have := B.sure_eq; unfold scanOf at this; rw [h1, h2] at this; exact this
  rw [e, ← (X.cost_eq hi).1]
  omega

/-- **A run without units comes back.** -/
theorem spent_back (X : Setting arch a ir plan fast H) (EL : EdgeLaws arch a ir plan fast E H) (hride : ∀ i, i < plan.blocks.size → Rides arch a ir plan fast E H i)
    {vm0 vmE : VmState} {i : Nat} {v : Int} {rs : List Meter.At} {m : X64Arch.MachineState × HostSide} (h : SpentAt arch a ir plan fast E sys vm0 vmE i v rs m)
    (hv : v < 0) (hlo : -2 ^ 30 ≤ v) : Back H m := by
  refine dead_back (Back := Back H) (S := SpentAt arch a ir plan fast E sys vm0 vmE) X.meter ?_ ?_ ?_ h hv hlo
  · intro i v rs m h
    obtain ⟨st, hi, G, e, S, hr⟩ := h.fund X EL
    refine ⟨by rw [ofPlan_headers_size]; exact hi, ?_⟩
    have hd : st.vm.frames.size ≤ ir.cfg.maxCallDepth := by
      rcases S.2.2.2 with ⟨hL, -⟩ | ⟨j, -, hE⟩
      · exact (hL.between X.abi).depth
      · obtain ⟨_, _, hL⟩ := EL.live hE; exact (hL.between X.abi).depth
    have : rs.length = st.vm.frames.size := by rw [hr]; simp [sites]
    have := X.cov.wf.callDepth_lt
    omega
  · intro i v rs m h hv1 ht hp hsu
    obtain ⟨st, hi, G, e, S, hr⟩ := h.fund X EL
    obtain ⟨-, c0, c27⟩ := X.cost_eq hi
    have hp : v < (meterAt ir plan i).paid := by
      have : v - (meterAt ir plan i).paid < 0 := hp
      omega
    have hs := (X.small hi).sure
    have hsu : v < ((meterAt ir plan i).sure : Int) := hsu
    have ev : st.vm.cu.toInt - (((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int) - v) = v := by omega
    by_cases hv0 : 0 ≤ (((drvInp plan).block i).blockMaxCu.toNat : Int) - v
    · have R := stood_run X EL (hride i hi) (vm0 := vm0) ⟨hv0, by omega⟩ (by omega) (by omega) (by omega) G S
      rw [ev, ite_eq_left (show Fails ir plan i v from ⟨ht, hp, hsu⟩)] at R
      obtain ⟨k, m', r, hs, hh⟩ := R
      exact ⟨k, m', r, hs, hh⟩
    · exact absurd (sure_le X hi) (by omega)
  · intro i v rs m h hv1 hv0
    obtain ⟨st, hi, G, e, S, hr⟩ := h.fund X EL
    obtain ⟨-, c0, c27⟩ := X.cost_eq hi
    have ev : st.vm.cu.toInt - (((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int) - v) = v := by omega
    have R := stood_run X EL (hride i hi) (vm0 := vm0) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) G S
    rw [ev] at R
    split at R
    · obtain ⟨k, m', r, hs, hh⟩ := R
      exact .inl ⟨k, m', r, hs, hh⟩
    have hcost : ∀ {n : Nat}, n ≤ ((drvInp plan).block i).blockMaxCu.toNat → n ≤ ((drvInp plan).headers[i]!).blockMaxCu.toNat := fun h => by
      rw [(header_eq hi).2.2]; exact h
    rcases R with O | ⟨n, k, st', m', s, cu, p, r, G', h', hL⟩
    · cases out_went X hi O G.side with
      | stood n k j st' m' pos path run side G' S' fits leaf =>
        obtain ⟨p1, p2⟩ := path.exact
        have p2 := p2 pos
        refine .inr ⟨j, n, rs, m', ⟨st', G', ?_, ?_⟩, fun hb => hb.before run side, pos, by omega, .near fits leaf (hcost (by omega))⟩
        · rw [show st'.vm.cu.toInt - (v - (n : Int)) = (((drvInp plan).block i).blockMaxCu.toNat : Nat) - v by omega]; exact S'
        · rw [hr, path.frames]
      | past n k st' m' pos path run side G' pc live =>
        obtain ⟨p1, p2⟩ := path.exact
        have p2 := p2 pos
        obtain ⟨_, _, k', t, -, -, r, hh⟩ := past_run (sys := sys) (H := H) X (by omega) pc live
        rw [ite_eq_right (by omega)] at hh
        exact .inl ⟨_, _, run.trans r, side, hh⟩
      | halts n k st' code vm vm' m' path P hh alike bad abort pos run side told =>
        have p1 := path.exact.1
        have := HaltsAt.less P hh (by
          by_cases h0 : 1 ≤ n
          · exact path.exact.2 h0
          · omega)
        have e2 : vm'.cu = vm.cu := alike.2.1
        exact .inl ⟨k, m', run, side, .of_low told (by rw [← e2]; omega)⟩
      | lost n k st' m' path P short pos run side told => exact .inl ⟨k, m', run, side, told⟩
    · have p1 := p.exact.1
      have hf := h'.funds
      have hs : m'.2 = m.2 := by rw [G'.side, p.side, ← G.side]
      rcases hand_spent (E := E) X hi h' (by omega) G' hL with hb | ⟨k', j, u, st2, m2, r2, hs2, u1, u2, G2, S2, way⟩
      · exact .inl (hb.before r hs)
      · refine .inr ⟨j, n + u, sites ir plan st2.vm.frames, m2, ⟨st2, G2, ?_, rfl⟩, fun hb => (hb.before r2 hs2).before r hs, by omega, by omega, ?_⟩
        · rw [show st2.vm.cu.toInt - (v - ((n + u : Nat) : Int)) = st2.vm.cu.toInt - (st'.vm.cu.toInt - ((((drvInp plan).block i).blockMaxCu.toNat : Nat) - v) - u) by omega]
          exact S2
        · rw [hr, ← p.frames]; exact way n (by omega)

#trjitt_verify_axioms hand_spent
#trjitt_verify_axioms spent_back

end Sim

end Trjitt.Backend.X64ProgramSim
