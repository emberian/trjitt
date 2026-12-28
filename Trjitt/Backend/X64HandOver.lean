import Trjitt.Backend.X64BlockWalk
import Trjitt.Backend.X64Overrun
import Trjitt.Backend.X64DeadRun

/-!
# From one block to the next

`Stood`: the host stands in front of the head of a block, at its door or on an edge into it. `stood_run`: from there the head sends the guest away, or the block runs to its
end (`body_run`). `label_arrive`, `behind_arrive`: from a label or from behind a block to the head of the next one. `hand_run`: what `exit` and calls at a block's end do.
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

/-! ## 1. The head of a block -/

/-- **In front of the head of block `i`**, for a guest with `β` units more than the meter stands for. -/
def Stood (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (E : Nat → VmState → Int → PackedIrState → State → Prop) (i : Nat) (vmE : VmState) (β : Int)
    (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  i < plan.blocks.size ∧ st.vm.pc = ((drvInp plan).block i).startPc.toNat ∧ st.coldMidBlock = false ∧
    ((LiveIn arch a ir plan vmE (doorAt ir plan i) st (-(meterAt ir plan i).phi + β) s ∧ Certified arch a ir plan vmE st s) ∨
      ∃ j, i = j + 1 ∧ E j vmE β st s)

/-- A debit and the units it is counted from move together. -/
theorem debit_shift {c d : Int64} {x y : Int} (h : d.toInt - x = c.toInt - y) : c.toBitVec - BitVec.ofInt 64 y = d.toBitVec - BitVec.ofInt 64 x := by
  have e1 : c.toBitVec = BitVec.ofInt 64 c.toInt := BitVec.ofInt_toInt.symm
  have e2 : d.toBitVec = BitVec.ofInt 64 d.toInt := BitVec.ofInt_toInt.symm
  rw [e1, e2, ← ofInt_sub64, ← ofInt_sub64, h]

theorem live_recu {vmE : VmState} {off : Nat} {x y : Int} {st : PackedIrState} {s : State} (h : LiveIn arch a ir plan vmE off st x s) (c : Int64)
    (e : st.vm.cu.toInt - x = c.toInt - y) : LiveIn arch a ir plan vmE off (st.atCu c) y s := X64MemBetween.Live.recu h (debit_shift e)

/-- Certificates do not speak of units. -/
theorem Certified.recu {vmE : VmState} {st : PackedIrState} {s : State} (h : Certified arch a ir plan vmE st s) (c : Int64) :
    Certified arch a ir plan vmE (st.atCu c) s := by
  obtain ⟨HL, hI, hA⟩ := h
  exact ⟨HL, { hI with inv := { hI.inv with } }, hA⟩

theorem Stood.rebase {i : Nat} {vmE : VmState} {β γ : Int} {st : PackedIrState} {s : State} (EL : EdgeLaws arch a ir plan fast E H)
    (h : Stood arch a ir plan E i vmE β st s) (c : Int64) (e : st.vm.cu.toInt - β = c.toInt - γ) : Stood arch a ir plan E i vmE γ (st.atCu c) s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.imp (fun ⟨k1, k2⟩ => ⟨live_recu k1 c (by omega), k2.recu c⟩) fun ⟨j, k1, k2⟩ => ⟨j, k1, EL.rebase c γ k2 e⟩⟩

/-- The C caller is told that the units ran out, and that none are left. -/
def Told0 (a : X64Abi) (t : State) : Prop := ∃ w : VmState, w.cu = 0 ∧ HaltRel a .outOfCompute w t

theorem Told0.of {vm : VmState} {t : State} (h : HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } t) : Told0 a t := ⟨_, rfl, h⟩

/-- The guest surely runs out in block `i`, and the plan looks. -/
abbrev Fails (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (v : Int) : Prop :=
  (meterAt ir plan i).test = true ∧ v < (meterAt ir plan i).paid ∧ v < ((meterAt ir plan i).sure : Int)

/-- **From the label for want of units to the C caller.** -/
theorem spent_run (X : Setting arch a ir plan fast H) {vmE : VmState} {d : Int} {st : PackedIrState} {s : State}
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 5)) st d s) :
    ExecReach arch.profile s (HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  have h := X.cov.fits
  have hB : Between arch.profile a (compileX64 ir plan).code ir.version ir.cfg st.vm (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)
      (finalAt ir plan (ir.numSlots + 5)) st (d - 1 + 1) s := by rw [show d - 1 + 1 = d by omega]; exact hL.between X.abi
  obtain ⟨p, p1, p2, x⟩ := hB.exitSite X.room X.img
  have z : RunIn arch.profile a (compileX64 ir plan).code 0 s := ⟨X.abi, x.env, by omega⟩
  have hT := testedEpi_compiled h
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  rw [← land_fixed h (show 5 < 21 by decide)] at h0
  exact oocExit_haltRel (vm := { st.vm with cu := st.vm.cu - 1 }) X.abi x (Nat.zero_le _) h0 (fun i => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl) rfl hT

/-- **The head of block `i` and the block.** `β` covers what the guest itself cannot pay. -/
theorem stood_run (X : Setting arch a ir plan fast H) (EL : EdgeLaws arch a ir plan fast E H) {i : Nat} (hride : Rides arch a ir plan fast E H i) {vm0 vmE : VmState}
    {β : Int} (hβ : 0 ≤ β ∧ β < 2 ^ 62) {st : PackedIrState} {m : X64Arch.MachineState × HostSide} (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hlo : -2 ^ 62 < st.vm.cu.toInt - β - ((drvInp plan).block i).blockMaxCu.toNat)
    (hfund : (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt) (G : Guest ir plan fast sys vm0 vmE st m.2) (S : Stood arch a ir plan E i vmE β st m.1.1) :
    if Fails ir plan i (st.vm.cu.toInt - β) then ∃ k m', StepN (arch.oracleMachine H) k m m' ∧ m'.2 = m.2 ∧
        Told0 a m'.1.1
      else Out arch a ir plan fast E H i vm0 vmE β st m ∨ Hand arch a ir plan fast H i vm0 vmE β st m := by
  obtain ⟨hi, hpc, hcold, hS⟩ := S
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have spent : ∀ {k : Nat} {m' : X64Arch.MachineState × HostSide} {d : Int}, StepN (arch.oracleMachine H) k m m' → m'.2 = m.2 →
      LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 5)) st d m'.1.1 → ∃ k m', StepN (arch.oracleMachine H) k m m' ∧ m'.2 = m.2 ∧
        Told0 a m'.1.1 := fun {k m' d} r hs hL => by
    obtain ⟨k', t, r', hh⟩ := of_execReach arch (spent_run X hL) m'.1.2
    exact ⟨_, (t, m'.2), r.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 r'), hs, .of hh⟩
  rcases hS with ⟨hL, hK⟩ | ⟨j, rfl, hE⟩
  · obtain ⟨e, h1, h2, h3⟩ := X.layout hi
    have wt : Walk (fixedIds ir (drvInp plan)) e (hot ir (drvInp plan) (i + 1)).1 := by rw [h2]; unfold blockFinish blockTail; infer_instance
    obtain ⟨k, mt, r, hc, C⟩ := head_run (fast := fast) (F := ir.cfg.stackFrameSize) (β := β) X.cov.fits X.starts hi' (X.small hi) ((h1.walk inferInstance).trans wt)
      ⟨by omega, by omega⟩ ⟨hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
    have r := X64Arch.stepN_oracle_of_machine arch H m.2 r
    split <;> rename_i hf
    · rw [ite_eq_left hf] at C
      exact spent r rfl ⟨C.rel, C.at_, C.inv.mem⟩
    · rw [ite_eq_right hf] at C
      refine body_run X hride hi hβ hcu2 h1 rfl rfl h2 (m := (mt, m.2)) (.refl st) r rfl inferInstance (.refl _) G
        ⟨hpc, hcold, by rw [Nat.sub_zero]; exact hfund, by simpa using C.rel, C.at_, C.inv⟩ (hK.calm hc) (X64MemCall.valsHold_start ir _ st.vm) fun he => ?_
      omega
  · have hpc' : st.vm.pc = plan.blocks[j + 1]!.startPc.toNat := by rw [(X.start_eq hi).1]; exact hpc
    have O := EL.opens hi hE hcold hpc' G ⟨hlo, by omega, hcu2⟩ hfund
    split at O <;> rename_i hf
    · rw [ite_eq_left hf]
      obtain ⟨k, m', r, hs, hL⟩ := O
      exact spent r hs hL
    · rw [ite_eq_right hf]
      rcases O with ⟨n, st', k, m', hn, p, r, G', es, e, pc, cu, w, hr, hle, ht, hd, C, hK, hV, hlast⟩ | O
      · exact body_run X hride hi hβ hcu2 hr rfl rfl ht p r (by rw [G'.side, p.side, ← G.side]) w hd G' C hK hV fun he => ⟨hn, hlast he⟩
      · exact .inl O

/-! ## 2. Ways to the next block -/

/-- The plan's entry for the block at a return site. A site without a block counts as one that looks. -/
def siteAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : Meter.At :=
  match (List.range plan.blocks.size).find? fun j => ((drvInp plan).block j).startPc.toNat == pc with
  | some j => meterAt ir plan j
  | none => { test := true }

theorem siteAt_block (hs : StartsWf ir (drvInp plan)) {j : Nat} (hj : j < plan.blocks.size) : siteAt ir plan ((drvInp plan).block j).startPc.toNat = meterAt ir plan j := by
  unfold siteAt
  cases hf : (List.range plan.blocks.size).find? fun k => ((drvInp plan).block k).startPc.toNat == ((drvInp plan).block j).startPc.toNat with
  | none =>
    have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    exact absurd (beq_self_eq_true _) this
  | some k =>
    have h1 := List.find?_some hf
    have h2 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have : k = j := hs.inj k j (by rw [ofPlan_headers_size]; exact h2) (by rw [ofPlan_headers_size]; exact hj) (UInt32.toNat_inj.mp (beq_iff_eq.mp h1))
    rw [this]

theorem siteAt_none {pc : Nat} (h : ∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat ≠ pc) : (siteAt ir plan pc).test = true := by
  unfold siteAt
  rw [List.find?_eq_none.mpr fun j hj => by simpa using h j (List.mem_range.mp hj)]

/-- The return sites of the pending calls, the last one first. -/
def sites (ir : PackedIrProg) (plan : MachPlan) (fs : Array CallFrame) : List Meter.At := fs.toList.reverse.map fun f => siteAt ir plan f.returnPc

theorem sites_push (fs : Array CallFrame) (f : CallFrame) : sites ir plan (fs.push f) = siteAt ir plan f.returnPc :: sites ir plan fs := by
  simp [sites]

theorem sites_pop {fs : Array CallFrame} (h : fs.size > 0) : sites ir plan fs = siteAt ir plan fs.back!.returnPc :: sites ir plan fs.pop := by
  have e : fs = fs.pop.push fs.back! := Array.eq_push_pop_back!_of_size_ne_zero (by omega)
  conv => lhs; rw [e]
  exact sites_push _ _

/-- **Where control goes without a call, a block starts or the program ends.** -/
theorem exits_land (X : Setting arch a ir plan fast H) {i tgt : Nat} (hi : i < plan.blocks.size) (h : Exits ir plan i tgt) :
    tgt = ir.numSlots ∨ tgt < ir.numSlots ∧ hotLeader ir tgt := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  have B := X.bounds hi
  rw [eS, eE] at B
  obtain ⟨q, h1, h2, h3, h4⟩ := h
  have hE : ((drvInp plan).block i).endPc.toNat = ir.numSlots ∨ ((drvInp plan).block i).endPc.toNat < ir.numSlots ∧ hotLeader ir ((drvInp plan).block i).endPc.toNat := by
    rcases B.stop with h | h
    · exact .inl h
    · by_cases he : ((drvInp plan).block i).endPc.toNat = ir.numSlots
      · exact .inl he
      · exact .inr ⟨by have := B.le; omega, h⟩
  have hlt : q < ir.numSlots := Nat.lt_of_lt_of_le h2 B.le
  have hw := X.cov.wf.operands q hlt
  have go : (ir.getSlot q).isBlockTerminator = true → tgt ∈ Reach.starts ir q (ir.getSlot q) → tgt < ir.numSlots →
      tgt = ir.numSlots ∨ tgt < ir.numSlots ∧ hotLeader ir tgt := fun k1 k2 k3 => .inr ⟨k3, B.lands X.heads h1 h2 k1 k2 k3⟩
  by_cases he : tgt = ((drvInp plan).block i).endPc.toNat
  · rw [he]; exact hE
  revert h4 hw go
  cases hop : ir.getSlot q with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    cases k <;> intro h4 hw go <;> rcases h4 with h4 | ⟨⟨_, h4⟩, hz⟩ | ⟨_, h4⟩ <;> simp only [endOf] at h4 <;>
      first
        | (cases h4; exact absurd rfl he)
        | (cases h4
           have hz : sp ≠ 0 := hz _ _ _ _ _ _ _ _ _ _ rfl
           have e : (if sp == 0 then 1 else sp.toNat) = sp.toNat := by rw [beq_eq_false_iff_ne.mpr hz]; rfl
           refine go rfl (by simp only [Reach.starts, Reach.successors, e]; exact List.mem_cons_self) ?_
           simp only [IrOpView.operandOk, macroSpan, e, Bool.and_eq_true, decide_eq_true_eq] at hw
           exact hw.2)
        | cases h4
  | _ =>
    intro h4 hw go
    rcases h4 with h4 | ⟨⟨_, h4⟩, hz⟩ | ⟨_, h4⟩ <;> simp only [endOf] at h4 <;>
      first
        | (cases h4; exact absurd rfl he)
        | (cases h4; exact go rfl List.mem_cons_self (by simp [IrOpView.operandOk, jumpOk] at hw; omega))
        | cases h4

/-- **The plan's constants agree on every such way.** -/
theorem exits_edge (X : Setting arch a ir plan fast H) {i tgt : Nat} (hi : i < plan.blocks.size) (h : Exits ir plan i tgt) :
    X64MeterCheck.EdgeOk (drvInp plan).headers (drvMeter ir (drvInp plan)) (meterAt ir plan i)
      ((meterAt ir plan i).phi - (meterAt ir plan i).charge + ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int))
      ((if (meterAt ir plan i).test then 0 else (meterAt ir plan i).run) + ((drvInp plan).block i).blockMaxCu.toNat) tgt := by
  obtain ⟨q, h1, h2, h3, h4⟩ := h
  have B := (X.meter.block i (by rw [ofPlan_headers_size]; exact hi)).end_ok
  dsimp only at B
  rw [X.ends hi h1 h2 (by rw [(X.strides hi).2 q h1 h2]; exact h3), (header_eq hi).2.2] at B
  rcases h4 with h4 | ⟨⟨_, h4⟩, -⟩ | ⟨_, h4⟩ <;> rw [h4] at B
  · exact B
  · exact B.1
  · exact B.2

/-- **At the label of a place control goes to**, in front of the head of the block there, or behind the last slot. `b` is the constant the way is counted with. -/
theorem label_arrive (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {β b : Int} {st : PackedIrState} {g : HostSide} {ms : X64Arch.MachineState} {tgt : Nat}
    (G : Guest ir plan fast sys vm0 vmE st g) (hpc : st.vm.pc = tgt) (hcold : tgt < ir.numSlots → st.coldMidBlock = false)
    (hl : tgt = ir.numSlots ∨ tgt < ir.numSlots ∧ hotLeader ir tgt)
    (hb : (∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = tgt → (meterAt ir plan j).phi = b) ∧
      ((∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat ≠ tgt) → b = 0))
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir tgt)) st (-b + β) ms.1) :
    (∃ j k mt, StepN arch.machine k ms mt ∧ ((drvInp plan).block j).startPc.toNat = tgt ∧ Stood arch a ir plan E j vmE β st mt.1) ∨
    (tgt = ir.numSlots ∧ LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st β ms.1) := by
  rcases hl with rfl | ⟨hlt, hl⟩
  · refine .inr ⟨rfl, ?_⟩
    have e : jumpId ir ir.numSlots = ir.numSlots + 9 := by unfold jumpId; exact ite_eq_right (Nat.lt_irrefl _)
    have hz : b = 0 := hb.2 fun j hj he => by have := X.starts.lt j (by rw [ofPlan_headers_size]; exact hj); omega
    rw [e, hz, Int.neg_zero, Int.zero_add] at hL
    exact hL
  · left
    have e : jumpId ir tgt = tgt := by unfold jumpId; exact ite_eq_left hlt
    rw [e] at hL
    obtain ⟨j, hj, hs⟩ := nearly_block X.cov.canon X.sysWf.pcWf (nearly_of_reach G.entry G.reach) (hpc ▸ hlt) (hpc ▸ hl)
    have hs' : ((drvInp plan).block j).startPc.toNat = tgt := by rw [← (X.start_eq hj).1, hs, hpc]
    obtain ⟨k, mt, r, hD, hK⟩ := X.to_door hj hs.symm (by rw [hs, hpc]; exact hL)
    refine ⟨j, k, mt, r, hs', hj, hpc.trans hs'.symm, hcold hlt, .inl ⟨?_, hK⟩⟩
    rw [hb.1 j hj hs']; exact hD

/-- The same for a way whose constant is 0. -/
theorem flat_way {tgt : Nat} (h : ∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = tgt → (meterAt ir plan j).phi = 0) :
    (∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = tgt → (meterAt ir plan j).phi = 0) ∧
      ((∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat ≠ tgt) → (0 : Int) = 0) := ⟨h, fun _ => rfl⟩

/-- **From where a callee returns to**, behind the caller's block. -/
theorem return_arrive (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {β : Int} {st : PackedIrState} {g : HostSide} {ms : X64Arch.MachineState} {e : EmitState}
    (R : ReturnsTo ir plan st.vm.pc e) (G : Guest ir plan fast sys vm0 vmE st g) (hcold : st.vm.pc < ir.numSlots → st.coldMidBlock = false)
    (hc : certsAt ir plan st.vm.pc = []) (hL : LiveIn arch a ir plan vmE (offAt ir plan e) st β ms.1) :
    (∃ j k mt, StepN arch.machine k ms mt ∧ ((drvInp plan).block j).startPc.toNat = st.vm.pc ∧ Stood arch a ir plan E j vmE β st mt.1) ∨
    (st.vm.pc = ir.numSlots ∧ ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st β mt.1) := by
  obtain ⟨i, B, hpc, hphi⟩ := R
  have hi : i < plan.blocks.size := by have := B.lt; rwa [ofPlan_headers_size] at this
  have hphi' : ∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = st.vm.pc → (meterAt ir plan j).phi = 0 :=
    fun j hj he => hphi j (by rw [ofPlan_headers_size]; exact hj) he
  obtain ⟨mu, k', s1, hT⟩ := tail_front (fast := fast) (F := ir.cfg.stackFrameSize) X.cov.fits X.starts B.lt B.ends B.walk B.tail
    ⟨hL.1, hL.2.1, hL.2.2, fun hq => G.framePos X hL hq⟩
  have hK : Certified arch a ir plan vmE st ms.1 := .none hL hc
  rcases hT with C2 | ⟨rfl, ⟨hk, hs, hnp⟩, C2⟩
  · obtain ⟨eS, eE, -⟩ := X.start_eq hi
    have hB := X.bounds hi
    rw [eE, ← hpc] at hB
    have hl : st.vm.pc = ir.numSlots ∨ st.vm.pc < ir.numSlots ∧ hotLeader ir st.vm.pc := by
      rcases hB.stop with h | h
      · exact .inl h
      · by_cases he : st.vm.pc = ir.numSlots
        · exact .inl he
        · exact .inr ⟨by have := hB.le; omega, h⟩
    rw [← hpc] at C2
    rcases label_arrive (E := E) (b := 0) X G rfl hcold hl (flat_way hphi') (by rw [Int.neg_zero, Int.zero_add]; exact ⟨C2.rel, C2.at_, C2.inv.mem⟩) with ⟨j, k, mt, r, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨j, _, mt, s1.trans r, h1, h2⟩
    · exact .inr ⟨h1, _, mu, s1, h2⟩
  · have hk' : i + 1 < plan.blocks.size := by rwa [ofPlan_headers_size] at hk
    obtain ⟨k2, mt, s2, hD, hK'⟩ := X.front_door hk' hnp ⟨C2.rel, C2.at_, C2.inv.mem⟩ hK
    have hs' : ((drvInp plan).block (i + 1)).startPc.toNat = st.vm.pc := hs.trans hpc.symm
    have := X.starts.lt (i + 1) hk
    exact .inl ⟨i + 1, _, mt, s1.trans s2, hs', hk', hs'.symm, hcold (by omega), .inl ⟨by rw [hphi' _ hk' hs', Int.neg_zero, Int.zero_add]; exact hD, hK'⟩⟩

/-! ## 3. What a block ends with -/

/-- The stepper is asked for a word when no units are left. -/
theorem mid_spent (X : Setting arch a ir plan fast H) (hcr : CallxLive ir plan) {vmE : VmState} {st : PackedIrState} {s : State} (hcu : st.vm.cu ≤ 0)
    (hA : AtMid arch a ir plan vmE st s) : ExecReach arch.profile s (X64ColdSim.Told a 0 .outOfCompute st.vm) := by
  have Y := X.stepper hcr
  obtain ⟨_, e, -, htok, hblank, hw⟩ := hA
  by_cases hb : X64ColdSim.Blank ir st.vm.pc
  · exact X64ColdSim.word_ooc Y.image (hblank hb).word.opc rfl hcu hw
  · simp only [X64ColdSim.Blank, not_or, Bool.not_eq_true, Classical.not_forall, Decidable.not_not] at hb
    obtain ⟨b1, i, b2⟩ := hb
    exact X64ColdSim.word_ooc Y.image (htok i b1 (Classical.not_not.mp b2)).word.opc rfl hcu hw

theorem Told0.of_told {vm : VmState} {t : State} (hle : vm.cu ≤ 0) (h : X64ColdSim.Told a 0 .outOfCompute vm t) : Told0 a t := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hle
  unfold X64ColdSim.Told at h
  split at h <;> rename_i hx
  · refine ⟨_, ?_, h⟩
    show Int64.ofInt (vm.cu.toInt - 0) = 0
    rw [show vm.cu.toInt - 0 = 0 by omega]; rfl
  · exact .of h

/-- **From an entry of the pc table** to the head of the block that starts there. -/
theorem table_arrive (X : Setting arch a ir plan fast H) (hcr : CallxLive ir plan) {vm0 vmE : VmState} {β : Int} {st : PackedIrState} {g : HostSide}
    {ms : X64Arch.MachineState} (G : Guest ir plan fast sys vm0 vmE st g) (hlt : st.vm.pc < ir.numSlots) (hl : ir.isLeader st.vm.pc = true) (hcold : st.coldMidBlock = false)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan st.vm.pc).toNat) st β ms.1) :
    ∃ j k mt, StepN arch.machine k ms mt ∧ ((drvInp plan).block j).startPc.toNat = st.vm.pc ∧ Stood arch a ir plan E j vmE β st mt.1 := by
  obtain ⟨id, h1, h2, h3, h4, h5⟩ := (X.cov.mid hcr).targets.leader _ hlt hl
  have hid : id < plan.blocks.size := by rwa [ofPlan_headers_size] at h1
  have hphi := (X.small hid).phi
  obtain ⟨k, mt, r, hL'⟩ := door_enter X.cov.fits hcr.1 (X.cov.mid hcr).targets X.starts (X.cov.mid hcr).small h1 hlt h2 h3 h4 h5 (by omega) hL
  obtain ⟨eS, -, -⟩ := X.start_eq hid
  obtain ⟨k', mt', r', hD, hK⟩ := X.to_door hid (by rw [eS]; exact h4.symm) (by rw [eS, h4]; exact hL')
  exact ⟨id, _, mt', r.trans r', h4, hid, h4.symm, hcold, .inl ⟨by rw [show -(meterAt ir plan id).phi + β = β - (meterAt ir plan id).phi by omega]; exact hD, hK⟩⟩

/-- **From behind a call out of the program's text** to the head of the block there. The dispatch looks at the meter behind the last slot. -/
theorem mid_arrive (X : Setting arch a ir plan fast H) (hcr : CallxLive ir plan) {vm0 vmE : VmState} {β : Int} {st : PackedIrState} {g : HostSide}
    {ms : X64Arch.MachineState} (G : Guest ir plan fast sys vm0 vmE st g) (hcold : st.coldMidBlock = false)
    (hv : -2 ^ 62 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (hL : LiveIn arch a ir plan vmE (midPop ir plan + (popTail .mid).flatten.length) st β ms.1)
    (h16 : load64 ms.1.proc.mm.mem (Addr.add (ms.1.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 st.vm.pc)
    (hle : st.vm.pc ≤ ir.numSlots) (hl : st.vm.pc < ir.numSlots → ir.isLeader st.vm.pc = true) :
    ∃ k mt, StepN arch.machine k ms mt ∧ ((∃ j, ((drvInp plan).block j).startPc.toNat = st.vm.pc ∧ Stood arch a ir plan E j vmE β st mt.1) ∨
      (st.vm.pc = ir.numSlots ∧ LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st β mt.1) ∨ (st.vm.cu.toInt - β ≤ 0 ∧ Told0 a mt.1)) := by
  have hF := X.cov.fits
  have e1 : (Int64.ofInt (st.vm.cu.toInt - β)).toInt = st.vm.cu.toInt - β := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hL0 := live_recu (y := 0) hL (Int64.ofInt (st.vm.cu.toInt - β)) (by rw [e1]; omega)
  obtain ⟨k, mt, r, h⟩ := of_execReach arch (mid_return (st := st.atCu (Int64.ofInt (st.vm.cu.toInt - β))) hF (X.stepper hcr) X.abi X.room X.img hcr.1 hL0 h16 hle hl) ms.2
  have back : ∀ {off : Nat}, LiveIn arch a ir plan vmE off (st.atCu (Int64.ofInt (st.vm.cu.toInt - β))) 0 mt.1 → LiveIn arch a ir plan vmE off st β mt.1 := fun hx =>
    live_recu (y := β) hx st.vm.cu (by show (Int64.ofInt (st.vm.cu.toInt - β)).toInt - 0 = _; rw [e1]; omega)
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨j, k1, mu, s1, hs, S⟩ := table_arrive (E := E) X hcr G h1 h2 hcold (back h3)
    exact ⟨_, mu, r.trans s1, .inl ⟨j, hs, S⟩⟩
  · have e9 : land ir plan (ir.numSlots + 9).toUInt32 = finalAt ir plan (ir.numSlots + 9) := land_fixed hF (by decide)
    exact ⟨k, mt, r, .inr (.inl ⟨Nat.le_antisymm hle h1, by rw [← e9]; exact back h3⟩)⟩
  · have h2' : (Int64.ofInt (st.vm.cu.toInt - β)).toInt ≤ 0 := by
      have := Int64.le_iff_toInt_le.mp h2; rwa [Int64.toInt_zero] at this
    rw [e1] at h2'
    exact ⟨k, mt, r, .inr (.inr ⟨h2', .of_told h2 h3⟩)⟩

/-- What the C caller is told when the guest halts with `code` in `vm` and the meter then stands at `v`. -/
def Tells (a : X64Abi) (code : ExitCode) (vm : VmState) (v : Int) (t : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  if 0 ≤ v then HaltRel a code { vm with cu := Int64.ofInt v } t ∧ (code = .ok → HostReads a vm.mem t policy)
  else Told0 a t

/-- **Behind the operation that ends block `i`**, for a guest `st` in front of it. -/
inductive Passed (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (E : Nat → VmState → Int → PackedIrState → State → Prop)
    {sys : SyscallHandler} (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) (vm0 vmE : VmState) (β : Int) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop
  | halts (k : Nat) (code : ExitCode) (vm : VmState) (m' : X64Arch.MachineState × HostSide) (h : stepPackedIr ir sys st = .halt code vm)
      (run : StepN (arch.oracleMachine H) k m m') (side : m'.2 = m.2) (same : HostSide.of vm = .of st.vm)
      (cost : vm.cu = st.vm.cu - 1) (told : Tells a code vm (st.vm.cu.toInt - 1 - β) m'.1.1)
  /-- At the head of block `j`. The way there is one the plan of the meter counts. -/
  | stood (c k j u : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (path : Goes ir sys c st st') (run : StepN (arch.oracleMachine H) k m m')
      (G : Guest ir plan fast sys vm0 vmE st' m'.2) (side : m'.2 = m.2) (cost : 1 ≤ u ∧ u ≤ 1024 ∧ st'.vm.cu = st.vm.cu - Int64.ofInt (u : Int))
      (h : Stood arch a ir plan E j vmE β st' m'.1.1)
      (way : ∀ n, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → Way (drvInp plan).headers (drvMeter ir (drvInp plan)) i (sites ir plan st.vm.frames) j
        (sites ir plan st'.vm.frames) (n + u))
  /-- Behind the last slot of the program. -/
  | past (c k u : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (path : Goes ir sys c st st') (run : StepN (arch.oracleMachine H) k m m')
      (G : Guest ir plan fast sys vm0 vmE st' m'.2) (side : m'.2 = m.2) (cost : 1 ≤ u ∧ u ≤ 1024 ∧ st'.vm.cu = st.vm.cu - Int64.ofInt (u : Int))
      (pc : st'.vm.pc = ir.numSlots) (live : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st' β m'.1.1)
  /-- Back in the C caller for want of units, where the guest has none either. -/
  | spent (c k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (path : Goes ir sys c st st') (run : StepN (arch.oracleMachine H) k m m')
      (side : m'.2 = m.2) (same : HostSide.of st'.vm = .of st.vm) (short : st.vm.cu.toInt - 1 - β ≤ 0) (cost : st'.vm.cu = st.vm.cu - 1)
      (told : Told0 a m'.1.1)
  /-- In the program's text, in the middle of a block. The stepper there counts exactly. -/
  | mid (k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (h : stepPackedIr ir sys st = .cont st') (run : StepN (arch.oracleMachine H) k m m')
      (G : Guest ir plan fast sys vm0 vmE st' m'.2) (side : m'.2 = m.2) (cost : st'.vm.cu = st.vm.cu - 1) (hcr : CallxLive ir plan) (cold : st'.coldMidBlock = true)
      (at_ : AtMid arch a ir plan vmE (st'.atCu (Int64.ofInt (st.vm.cu.toInt - 1 - β))) m'.1.1)

theorem Took.goes {c : Nat} {st st' : PackedIrState} (h : Took ir sys c st st') : Goes ir sys c st st' := ⟨st', 0, h, .refl _⟩

variable {i cu : Nat} {s : EmitState} {st : PackedIrState}

/-- The emitter behind the operation that ends the block. -/
abbrev HandAt.out (_ : HandAt ir plan i cu s st) : EmitState :=
  slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s (some ((drvInp plan).block i).startPc.toNat)

/-- What the layout says of that operation's code. -/
structure Laid (ir : PackedIrProg) (plan : MachPlan) (i cu : Nat) (s : EmitState) (st : PackedIrState) (e : EmitState) : Prop where
  hi'   : i < (drvInp plan).headers.size
  hlt   : st.vm.pc < ir.numSlots
  hcu   : ¬ st.vm.cu ≤ 0
  pred  : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1
  hT    : s.targets = drvTargets ir (drvInp plan)
  hwb   : CodeBufFixupsWf s.cb
  hext  : X64Ext e.cb (compileX64CodeBuf ir plan).1
  ends  : (scanOf ir (drvInp plan).headers[i]!).1 = endOf (ir.getSlot st.vm.pc) st.vm.pc (st.vm.pc + 1)

theorem HandAt.laid (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (h : HandAt ir plan i cu s st) : Laid ir plan i cu s st h.out := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  have hBd := X.bounds hi
  rw [eS, eE] at hBd
  have P := placed_block X.cov.fits X.starts hi'
  have ws : Walk (fixedIds ir (drvInp plan)) s h.out := inferInstance
  have hends := X.ends hi h.way h.lt (by rw [(X.strides hi).2 _ h.way h.lt]; rcases h.op with ho | ho
                                         · rw [ho]; exact h.last
                                         · rw [ho.stride.2.2.2.2]; exact h.last)
  rw [h.last] at hends
  have := h.funds
  exact ⟨hi', Nat.lt_of_lt_of_le h.lt hBd.le, not_nonpos (by omega), pred_toInt h.funds, h.walk.targets.trans P.targets, (P.good_at h.walk (ws.trans h.rest)).wf,
    P.ext_at (h.walk.trans ws) h.rest, hends⟩

/-- Extend the meter reading to the actual handoff reached by the compiled
    block (`stood_run`, `Hand` branch, zero bias). The header gives the planned
    debit. The register at the syscall reflects the actual path cost, including
    the syscall slot itself, and agrees with the handler's input. -/
theorem Hand.host_exact (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size)
    {r : Nat} (he : (scanOf ir (drvInp plan).headers[i]!).1 = .host r)
    {vm0 vmE : VmState} {m : X64Arch.MachineState × HostSide}
    (run : Hand arch a ir plan fast H i vm0 vmE 0 st m) :
    ∃ n k last t s cu hash, PPath ir sys n st last ∧ StepN (arch.oracleMachine H) k m t ∧
      HandAt ir plan i cu s last ∧ ir.getSlot last.vm.pc = .callSyscall hash ∧
      X64At arch.profile.feat a.codeBase (compileX64 ir plan).code (offAt ir plan s) t.1.1 ∧
      cu + 1 = (drvInp plan).headers[i]!.blockMaxCu.toNat ∧
      (t.1.1.cpu.gpr.get x64Cu).toInt = st.vm.cu.toInt - (n + 1 : Nat) ∧
      (t.1.1.cpu.gpr.get x64Cu).toInt = (syscallVm last).cu.toInt := by
  obtain ⟨n, k, last, t, s, cu, p, steps, _, hand, live⟩ := run
  have laid := hand.laid X hi
  have host : ∃ hash, ir.getSlot last.vm.pc = .callSyscall hash := by
    have endEq := laid.ends.symm.trans he
    have term := hand.op
    generalize ir.getSlot last.vm.pc = op at term endEq ⊢
    rcases term with rfl | tr
    · cases endEq
    cases op <;> first | exact tr.elim | exact ⟨_, rfl⟩ | cases endEq
  obtain ⟨hash, hop⟩ := host
  have zero := (X.meter.block i laid.hi').host_residual_zero he
  have paid := hand.paid
  unfold meterAt Meter.At.paid at paid
  have funds := hand.funds
  have high := Int64.toInt_lt last.vm.cu
  have reg : (t.1.1.cpu.gpr.get x64Cu).toInt = last.vm.cu.toInt - 1 :=
    X64MeterSim.boundary_toInt_exact live.1 rfl (by omega) (by omega)
  exact ⟨n, k, last, t, s, cu, hash, p, steps, hand, hop, live.2.1, by omega,
    by have := p.exact.1; omega, reg.trans laid.pred.symm⟩

#trjitt_verify_axioms Hand.host_exact

theorem start_header {j : Nat} (hj : j < plan.blocks.size) : ((drvInp plan).headers[j]!).startPc.toNat = ((drvInp plan).block j).startPc.toNat := by
  rw [(header_eq hj).1]

/-- **What the plan says of the slot behind a call**, for units counted from the last look. -/
theorem site_fits (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) {b : Int} {after pc : Nat}
    (hE : X64MeterCheck.EdgeOk (drvInp plan).headers (drvMeter ir (drvInp plan)) (meterAt ir plan i) b after pc)
    (hle : (if (meterAt ir plan i).test then 0 else (meterAt ir plan i).run) + ((drvInp plan).block i).blockMaxCu.toNat ≤ after) :
    Fits (drvInp plan).headers (drvMeter ir (drvInp plan)) i 0 (siteAt ir plan pc) := by
  by_cases hk : ∃ j, j < plan.blocks.size ∧ ((drvInp plan).block j).startPc.toNat = pc
  · obtain ⟨j, hj, hs⟩ := hk
    rw [← hs, siteAt_block X.starts hj]
    rcases (hE.1 j (by rw [ofPlan_headers_size]; exact hj) (by rw [start_header hj, hs])).2 with h | h
    · exact .inl h
    · refine .inr ?_
      rw [(header_eq hi).2.2]
      exact Nat.le_trans (by exact hle) h.1
  · exact .inl (siteAt_none fun j hj he => hk ⟨j, hj, he⟩)

theorem cost_header (hi : i < plan.blocks.size) {n : Nat} (h : n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat) : n + 1 ≤ ((drvInp plan).headers[i]!).blockMaxCu.toNat := by
  rw [(header_eq hi).2.2]; exact h

/-- **`exit` at the end of a block**: back to the caller, or to the C caller. -/
theorem hand_exit (X : Setting arch a ir plan fast H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {s : EmitState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) (hop : ir.getSlot st.vm.pc = .exit)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) :
    Passed arch a ir plan fast E H i vm0 vmE β st m := by
  have hF := X.cov.fits
  obtain ⟨hi', hlt, hcu, pred, hT, hwb, hext, -⟩ := h.laid X hi
  have cost : ∀ {n : Nat}, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → n + 1 ≤ ((drvInp plan).headers[i]!).blockMaxCu.toNat := cost_header hi
  have eMs : h.out =
      slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s := slotOut_memStart_eq (by rw [hop]; simp)
  have hr : Walk (fixedIds ir (drvInp plan)) h.out _ := h.rest
  rw [eMs] at hext hr
  rcases exit_run (sys := sys) (b0 := false) (b1 := false) hF X.starts X.cfg_eq X.cov.wf X.abi X.room X.img h.paid hv hcu2 hop G.leaf
    (FrameSaves.kept_of_nearly X.cov.wf X.sysWf (nearly_of_reach G.entry G.reach) hlt) hcu hlt h.cold hT hwb hext
    (hr.tasks.trans (hot_tasks_mid ir plan hi')) hL with ⟨g1, g2⟩ | ⟨g0, g1, g2⟩
  · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
    refine .halts k .ok _ (mt, m.2) g1 (X64Arch.stepN_oracle_of_machine arch H m.2 r1) rfl rfl rfl ?_
    unfold Tells
    split at r2 <;> rename_i hx
    · rw [ite_eq_left hx]; exact ⟨r2.1, fun _ => r2.2⟩
    · rw [ite_eq_right hx]; exact .of r2
  · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
    have G' : Guest ir plan fast sys vm0 vmE { vm := returnedVm st st.vm.frames.back! } m.2 :=
      ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => by rw [G.leaf hc] at g0; exact absurd g0 (by decide), G.stack,
        fun hc f hf => G.back hc f (pop_mem (show f ∈ st.vm.frames.pop from hf)), fun f hf => G.rets f (pop_mem (show f ∈ st.vm.frames.pop from hf))⟩
    have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
    have way : ∀ {j : Nat}, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = st.vm.frames.back!.returnPc →
        ∀ n, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → Way (drvInp plan).headers (drvMeter ir (drvInp plan)) i (sites ir plan st.vm.frames) j
          (sites ir plan st.vm.frames.pop) (n + 1) := fun {j} hj hs n hn => by
      refine .back ?_ (cost hn)
      rw [sites_pop g0, ← hs, siteAt_block X.starts hj]
    have goes : Goes ir sys 1 st { vm := returnedVm st st.vm.frames.back! } := Took.goes (.inl ⟨g1, rfl⟩)
    have rest : ∀ {k1 : Nat} {mu : X64Arch.MachineState}, StepN arch.machine k1 mt mu → StepN (arch.oracleMachine H) (k + k1) m (mu, m.2) :=
      fun r => run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r)
    rcases r2 with ⟨e', R, r3⟩ | ⟨hcr, r2, r3⟩
    · rcases return_arrive (E := E) X R G' (fun _ => rfl) (G.rets _ (back_mem g0)) r3 with ⟨j, k1, mu, s1, hs, S⟩ | ⟨h9, k1, mu, s1, hL9⟩
      · exact .stood 1 _ j 1 _ (mu, m.2) goes (rest s1) G' rfl ⟨by decide, by decide, rfl⟩ S (way S.1 hs)
      · exact .past 1 _ 1 _ (mu, m.2) goes (rest s1) G' rfl ⟨by decide, by decide, rfl⟩ h9 hL9
    · have hbk := G.back hcr _ (back_mem g0)
      have e2 : (returnedVm st st.vm.frames.back!).cu.toInt = st.vm.cu.toInt - 1 := pred
      obtain ⟨k1, mu, s1, h⟩ := mid_arrive (E := E) X hcr G' rfl (by rw [show ({ vm := returnedVm st st.vm.frames.back! } : PackedIrState).vm.cu.toInt = _ from e2]; exact hv)
        r2 r3 hbk.1 hbk.2.1
      rw [show ({ vm := returnedVm st st.vm.frames.back! } : PackedIrState).vm.cu.toInt = _ from e2] at h
      rcases h with ⟨j, hs, S⟩ | ⟨h9, hL9⟩ | ⟨h0, T⟩
      · exact .stood 1 _ j 1 _ (mu, m.2) goes (rest s1) G' rfl ⟨by decide, by decide, rfl⟩ S (way S.1 hs)
      · exact .past 1 _ 1 _ (mu, m.2) goes (rest s1) G' rfl ⟨by decide, by decide, rfl⟩ h9 hL9
      · exact .spent 1 _ _ (mu, m.2) goes (rest s1) rfl rfl h0 rfl T

/-- The frame a call leaves is as good as the ones below it. -/
theorem calls_kept (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (h : HandAt ir plan i cu s st) (hop : Transfers ir (ir.getSlot st.vm.pc))
    (hlt : st.vm.pc < ir.numSlots) {vm0 vmE : VmState} {g : HostSide} (G : Guest ir plan fast sys vm0 vmE st g) :
    (∀ f ∈ st.vm.frames.push (guestFrame st), certsAt ir plan f.returnPc = []) ∧
    (((∃ t, ir.getSlot st.vm.pc = .callImm t) ∨ ∃ r, ir.getSlot st.vm.pc = .callReg r) → CallxLive ir plan →
      ∀ f ∈ st.vm.frames.push (guestFrame st), BackOk ir plan f) := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  have hcert := X.bare hi (by rw [eS]; exact h.way) (by rw [eE]; exact h.lt) hop
  refine ⟨fun f hf => ?_, fun hq hcr f hf => ?_⟩ <;> rcases Array.mem_push.mp hf with hf | rfl
  · exact G.rets f hf
  · exact hcert
  · exact G.back hcr f hf
  · obtain ⟨b1, b2⟩ := back_split ((X.cov.mid hcr).calls _ hlt hq)
    exact ⟨(after_le b1 hlt).1, (after_le b1 hlt).2, b2⟩

/-- A callee returns behind the block of its call. -/
theorem returns_behind (hi : i < plan.blocks.size) (h : HandAt ir plan i cu s st) (hop : Transfers ir (ir.getSlot st.vm.pc)) {after : Nat}
    (hE : X64MeterCheck.EdgeOk (drvInp plan).headers (drvMeter ir (drvInp plan)) (meterAt ir plan i) 0 after (st.vm.pc + 1)) :
    ReturnsTo ir plan (st.vm.pc + 1) h.out := .hot i (h.behind hop) h.last.symm fun j hj hs =>
  (hE.1 j hj (by rw [start_header (by rwa [ofPlan_headers_size] at hj)]; exact hs)).1

/-- **A direct call at the end of a block**: into the callee, or over one whose work the block does itself. -/
theorem hand_call (X : Setting arch a ir plan fast H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {s : EmitState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) {t : UInt32} (hop' : ir.getSlot st.vm.pc = .callImm t)
    (hop : Transfers ir (ir.getSlot st.vm.pc)) (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hcu2 : st.vm.cu.toInt < 2 ^ 62) (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) :
    Passed arch a ir plan fast E H i vm0 vmE β st m := by
  have hF := X.cov.fits
  obtain ⟨hi', hlt, hcu, pred, hT, hwb, hext, hends⟩ := h.laid X hi
  have cost : ∀ {n : Nat}, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → n + 1 ≤ ((drvInp plan).headers[i]!).blockMaxCu.toNat := cost_header hi
  obtain ⟨waits, pushed⟩ := calls_kept X hi h hop hlt G
  let ms := some ((drvInp plan).block i).startPc.toNat
  have Bend := (X.meter.block i hi').end_ok
  dsimp only at Bend
  rw [hends, (header_eq hi).2.2, hop'] at Bend
  have hBd := X.bounds hi
  rw [(X.start_eq hi).1, (X.start_eq hi).2.1] at hBd
  have hv' : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false := by rw [hop'] at hop; exact hop
  have hcalls := X.calls hlt hop'
  have htn : t.toNat < ir.numSlots := by simpa using (Bool.or_eq_false_iff.mp hv').1
  have hne : (ir.getSlot t.toNat == .empty) = false := (Bool.or_eq_false_iff.mp hv').2
  have hkept := hBd.lands X.heads h.way h.lt (by rw [hop']; rfl) (i := t.toNat) (by
    rw [hop']; show _ ∈ (if ir.getSlot t.toNat == .empty then _ else _)
    rw [hne]; exact List.mem_cons_self) htn
  have hblk := called_block X.cov.canon X.sysWf.pcWf (nearly_of_reach G.entry G.reach) hlt hop' htn hkept
  have hse := stack_of_live hL
  have hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧ st.vm.mem.stack.writable = vm0.mem.stack.writable :=
    ⟨hse.1.trans G.stack.1, hse.2.trans G.stack.2⟩
  obtain ⟨b1, b2, b3, -⟩ : (meterAt ir plan i).leaf = false ∧ _ ∧ (∀ j, j < (drvInp plan).headers.size → _ → _) ∧ _ := Bend
  -- the way behind the call, counted with the callee's units
  obtain ⟨jt, hjt, hst⟩ := hblk
  have hst' : ((drvInp plan).block jt).startPc.toNat = t.toNat := by rw [← (X.start_eq hjt).1]; exact hst
  have hE := b3 jt (by rw [ofPlan_headers_size]; exact hjt) (by rw [start_header hjt]; exact hst')
  have R := returns_behind hi h hop hE
  have hcert := waits (guestFrame st) (Array.mem_push_self)
  have hrun := call_mem_run (sys := sys) (b0 := false) (b1 := false) (vm0 := vm0) (memStart := ms) hF X.starts
    (fun j hj hp => X.cov.pro0 j (by rwa [← ofPlan_headers_size]) hp) ⟨jt, hjt, hst⟩ X.cfg_eq X.cov.wf X.abi X.room X.img X.mem
    (fun hbum => let c := G.cover (X.cov.memFast hbum); ⟨c.covers, c.writable, c.small⟩)
    (fun hbum => G.reach.frameInv (X.cov.fixed (X.cov.memFast hbum)) X.sysWf.pcWf (fun _ _ _ h => X.sysWf.fp h) (top := vm0.getReg 10)
    ⟨G.entry.regsWf, by show vm0.getReg 10 = _; rw [G.entry.frames]; simp, fun i hi => by rw [G.entry.frames] at hi; simp at hi, by rw [G.entry.frames]; exact Nat.zero_le _⟩ rfl)
    hstk (fun hbum => G.framePos X hL (X.cov.memFast hbum))
    (fun start hm => by dsimp only [ms] at hm; injection hm with hm; subst hm; exact h.vals)
    h.paid hv hcu2 hfund hop' hv' hcu hlt h.cold hT hwb hext
    (fun _ _ => h.rest.tasks.trans (hot_tasks_hot ir plan hi')) ⟨_, R, rfl⟩ (R.inside hF X.starts) hL
  obtain ⟨k, mt, r1, r2⟩ := of_execReach arch hrun m.1.2
  have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
  have rest : ∀ {k1 : Nat} {mu : X64Arch.MachineState}, StepN arch.machine k1 mt mu → StepN (arch.oracleMachine H) (k + k1) m (mu, m.2) :=
    fun r => run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r)
  rcases r2 with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨steps, vm', hsteps, hgp, hpc', hfr', hside', -, -, ⟨u, u1, u2, u3⟩, g2⟩
  · refine .halts k _ _ (mt, m.2) g1 run rfl rfl rfl ?_
    unfold Tells
    split at g2 <;> rename_i hx
    · rw [ite_eq_left hx]; exact ⟨g2, fun e => nomatch e⟩
    · rw [ite_eq_right hx]; exact .of g2
  · have G' : Guest ir plan fast sys vm0 vmE { vm := calledVm ir st t.toNat } m.2 :=
      ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => (by rw [hcalls] at hc; cases hc), G.stack, pushed (.inl ⟨t, hop'⟩), waits⟩
    have hpro : drvHasPro ir (drvInp plan) t.toNat = true := by
      have := (directProFor_valid hF X.starts hlt hop' htn hne ⟨jt, hjt, hst⟩).1
      unfold drvHasPro bne; rw [this]; rfl
    have Bj := X.meter.block jt (by rw [ofPlan_headers_size]; exact hjt)
    have ep := Bj.entry_phi (.inl (by rw [start_header hjt, hst']; exact hpro))
    have et := Bj.callee_test (by rw [start_header hjt, hst']; exact hpro)
    have only : ∀ j, j < plan.blocks.size → ((drvInp plan).block j).startPc.toNat = t.toNat → j = jt := fun j hj hs =>
      X.starts.inj j jt (by rw [ofPlan_headers_size]; exact hj) (by rw [ofPlan_headers_size]; exact hjt) (UInt32.toNat_inj.mp (hs.trans hst'.symm))
    have hL' : LiveIn arch a ir plan vmE (finalAt ir plan (jumpId ir t.toNat)) { vm := calledVm ir st t.toNat } (-0 + β) mt.1 := by
      rw [jumpId, ite_eq_left htn, Int.neg_zero, Int.zero_add]; exact g2
    rcases label_arrive (E := E) (b := 0) X G' rfl (fun _ => rfl) (.inr ⟨htn, hkept⟩) (flat_way fun j hj hs => by rw [only j hj hs]; exact ep) hL' with
      ⟨j, k1, mu, s1, hs, S⟩ | ⟨h9, -⟩
    · refine .stood 1 _ j 1 _ (mu, m.2) (Took.goes (.inl ⟨g1, rfl⟩)) (rest s1) G' rfl ⟨by decide, by decide, rfl⟩ S fun n hn => ?_
      obtain rfl := only j S.1 hs
      show Way _ _ _ _ _ (sites ir plan (st.vm.frames.push (guestFrame st))) _
      rw [sites_push]
      exact .call b1 (et.imp_right (·.1)) (site_fits X hi hE (Nat.le_add_right _ _)) (cost hn)
    · exact absurd (show t.toNat = ir.numSlots from h9) (by omega)
  · have G' : Guest ir plan fast sys vm0 vmE (PackedIrState.clearWins vm') m.2 :=
      ⟨G.entry, G.cover, PackedReach.gpath G.reach hgp, G.side.trans hside'.symm,
        fun hc => hfr'.trans (G.leaf hc), G.stack,
        fun hc => by rw [show (PackedIrState.clearWins vm').vm.frames = st.vm.frames from hfr']; exact G.back hc,
        by rw [show (PackedIrState.clearWins vm').vm.frames = st.vm.frames from hfr']; exact G.rets⟩
    have hgoes : ∃ c, Goes ir sys c st (PackedIrState.clearWins vm') := by
      cases hgp with
      | refl => omega
      | step t p => exact ⟨_, _, _, t, p⟩
    obtain ⟨c, hgoes⟩ := hgoes
    have R' : ReturnsTo ir plan (PackedIrState.clearWins vm').vm.pc h.out := by show ReturnsTo ir plan vm'.pc _; rw [hpc']; exact R
    rcases return_arrive (E := E) X R' G' (fun _ => rfl) (by show certsAt ir plan vm'.pc = []; rw [hpc']; exact hcert) g2 with
      ⟨j, k1, mu, s1, hs, S⟩ | ⟨h9, k1, mu, s1, hL9⟩
    · refine .stood c _ j u _ (mu, m.2) hgoes (rest s1) G' rfl ⟨u1, u2, u3⟩ S fun n hn => ?_
      have hs1 : ((drvInp plan).block j).startPc.toNat = st.vm.pc + 1 := hs.trans hpc'
      show Way _ _ _ _ _ (sites ir plan vm'.frames) _
      rw [hfr']
      have hf := site_fits X hi hE (Nat.le_add_right _ _)
      rw [← hs1, siteAt_block X.starts S.1] at hf
      refine .over hf ?_ b1 (by have := cost hn; omega)
      exact (hE.1 j (by rw [ofPlan_headers_size]; exact S.1) (by rw [start_header S.1]; exact hs1)).2.imp_right (·.2.2)
    · exact .past c _ u _ (mu, m.2) hgoes (rest s1) G' rfl ⟨u1, u2, u3⟩ h9 hL9

/-- **An indirect call at the end of a block.** -/
theorem hand_callReg (X : Setting arch a ir plan fast H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {s : EmitState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st) {r : Sbpf.Reg} (hop' : ir.getSlot st.vm.pc = .callReg r)
    (hop : Transfers ir (ir.getSlot st.vm.pc)) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) :
    Passed arch a ir plan fast E H i vm0 vmE β st m := by
  have hF := X.cov.fits
  obtain ⟨hi', hlt, hcu, pred, hT, hwb, hext, hends⟩ := h.laid X hi
  have cost : ∀ {n : Nat}, n + 1 ≤ ((drvInp plan).block i).blockMaxCu.toNat → n + 1 ≤ ((drvInp plan).headers[i]!).blockMaxCu.toNat := cost_header hi
  obtain ⟨waits, pushed⟩ := calls_kept X hi h hop hlt G
  let ms := some ((drvInp plan).block i).startPc.toNat
  have Bend := (X.meter.block i hi').end_ok
  dsimp only at Bend
  rw [hends, (header_eq hi).2.2, hop'] at Bend
  have eMs : h.out =
      slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s := slotOut_memStart_eq (by rw [hop']; simp)
  obtain ⟨b1, b2, b3, b4⟩ : (meterAt ir plan i).leaf = false ∧ (meterAt ir plan i).test = true ∧ _ ∧ _ := Bend
  have R := returns_behind hi h hop b4
  have hret : RetAt ir plan a.codeBase (st.vm.pc + 1) (a.codeBase.add (offAt ir plan
      (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s))) := by rw [← eMs]; exact ⟨_, R, rfl⟩
  have hr : Walk (fixedIds ir (drvInp plan)) h.out _ := h.rest
  rw [eMs] at hext hr
  have hcr := X.live (nearly_of_reach G.entry G.reach) hlt hop'
  rcases callReg_run_beta (sys := sys) (H := H) hF X.starts hcr.1 X.cfg_eq X.cov.canon.toMachPlanWf.numSlots_eq X.cov.wf (X.stepper hcr) X.abi X.room X.img h.paid hv hop'
    hcu hlt h.cold hwb hext (hr.tasks.trans (hot_tasks_exit ir plan hi')) hret hL with ⟨code, vm, g1, g2⟩ | ⟨tgt, htn, g1, g2⟩
  · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
    have hok := stepPackedIr_slot_not_ok h.cold (by rw [hop']; simp) (by rw [hop']; simp) g1
    have hsd : HostSide.of vm = .of st.vm ∧ vm.cu = st.vm.cu - 1 := by
      have k := stepOpView_side ir sys (ir.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := st) (by rw [hop']; simp)
      rw [Arm64SliceSim.stepPackedIr_hot hcu hlt h.cold hop'] at g1
      simp only [stepOpView] at g1
      (repeat' split at g1) <;> cases g1 <;> exact ⟨rfl, rfl⟩
    refine .halts k code vm (mt, m.2) g1 (X64Arch.stepN_oracle_of_machine arch H m.2 r1) rfl hsd.1 hsd.2 ?_
    unfold Tells
    split at r2 <;> rename_i hx
    · rw [ite_eq_left hx]; exact ⟨r2, fun e => absurd e hok⟩
    · rw [ite_eq_right hx]; exact .of r2
  · obtain ⟨k, mt, r1, r2⟩ := of_execReach arch g2 m.1.2
    have G' : Guest ir plan fast sys vm0 vmE (PackedIrState.clearWins (calledVm ir st tgt) (!ir.isLeader tgt)) m.2 :=
      ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => (by rw [X.regCalls hcr.1] at hc; cases hc), G.stack, pushed (.inr ⟨r, hop'⟩), waits⟩
    have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
    rcases r2 with ⟨hl, r2⟩ | ⟨hl, r2⟩
    · rw [hl] at G' g1
      obtain ⟨j, k1, mu, s1, hs, S⟩ := table_arrive (E := E) X hcr G' htn hl rfl r2
      exact .stood 1 _ j 1 _ (mu, m.2) (Took.goes (.inl ⟨g1, rfl⟩)) (run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 s1)) G' rfl
        ⟨by decide, by decide, rfl⟩ S fun n hn => .far b2
    · rw [hl] at G' g1
      exact .mid k _ (mt, m.2) g1 run G' rfl rfl hcr rfl r2

/-- **`exit` or a call at the end of a block.** -/
theorem hand_run (X : Setting arch a ir plan fast H) {i cu : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {s : EmitState} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (h : HandAt ir plan i cu s st)
    (hsys : ∀ x, ir.getSlot st.vm.pc ≠ .callSyscall x) (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hcu2 : st.vm.cu.toInt < 2 ^ 62) (G : Guest ir plan fast sys vm0 vmE st m.2) (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) m.1.1) :
    Passed arch a ir plan fast E H i vm0 vmE β st m := by
  rcases h.op with hop | hop
  · exact hand_exit X hi h hop hv hcu2 G hL
  · cases hop' : ir.getSlot st.vm.pc with
    | callImm t => exact hand_call X hi h hop' hop hfund hv hcu2 G hL
    | callReg r => exact hand_callReg X hi h hop' hop hv G hL
    | callSyscall x => exact absurd hop' (hsys x)
    | _ => rw [hop'] at hop; exact hop.elim

end Sim

end Trjitt.Backend.X64ProgramSim
