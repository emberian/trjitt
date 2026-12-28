import Trjitt.Backend.X64ColdMidSim
import Trjitt.Backend.X64PcTableBody
import Trjitt.Backend.X64ColdBlockRun

/-!
# The mid-block machinery of a compiled program

For a compiled program with indirect calls, `compiled_mid` places everything `mid_step` and `mid_enter` need in the image but the
contents of the pc table: the stepper's mid-block cases and tail, and the shared entry.
-/

namespace Trjitt.Backend.X64ColdCompiled
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (as_list l_alu32rr l_mov32ri jmp_as_list)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem l_mov64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) :
    emitMov64rm b d base disp = emitX64List b (Trjitt.Emit.X64Encoder.mov64rm d base disp) :=
  as_list (emitMov64rm_bytes b d base disp) (by rcases b with ⟨_, _, _⟩; rfl) (by rcases b with ⟨_, _, _⟩; rfl)

theorem midEntry_items (b : CodeBuf) (t : UInt32) : emitX64ColdMidEntry b t = emitItems b (midEntryItems t) := by
  unfold emitX64ColdMidEntry
  dsimp only
  rw [l_mov64rm, l_mov64rm, l_mov32ri, l_push64, l_alu32rr, jmp_as_list]
  rfl

attribute [local irreducible] LAt

/-- The placements, for a listed stepper whose configuration is known by an equation. -/
theorem mid_of_listed {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig}
    {mc : X64ColdMidConfig} {dict bias : Nat} (hm : mid = some mc) (h : Listed img off n k (coreL n pool tl ts epi mid dict bias))
    (hend : EndsIn img k (coreL n pool tl ts epi mid dict bias)) :
    MidCode img off n bias pool mc (lid n (midEnd (some mc) + 2)) (lid n (midEnd (some mc) + 2 + 1)) ∧
      MidHalt img off n bias epi ∧
      ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD := by
  subst hm
  exact ⟨midCode_of h.lat hend, midHalt_of h.lat hend, fun kD hkD => midCases_of h.lat hend hkD⟩

section
variable {ir : PackedIrProg} {plan : MachPlan}

/-- The configuration of the mid-block part of the stepper. -/
abbrev midCfg (ir : PackedIrProg) (plan : MachPlan) : X64ColdMidConfig where
  ver := ir.version
  cfg := plan.cfg
  numSlots := ir.numSlots
  hasSyscalls := plan.hasSyscalls
  pcTableTgt := (ir.numSlots + 7).toUInt32
  coldMidTgt := (ir.numSlots + 19).toUInt32
  coldStepCoreTgt := (ir.numSlots + 16).toUInt32
  syscallTrampTgt := (ir.numSlots + 8).toUInt32
  overrunStubTgt := (ir.numSlots + 9).toUInt32

theorem midConfig_eq (hcr : plan.hasCallReg = true) : midConfig ir (drvInp plan) = some (midCfg ir plan) := by
  unfold midConfig
  rw [ite_eq_left (show (drvInp plan).info.hasCallReg = true from hcr)]
  rfl

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

/-- The shared mid-block entry. -/
theorem compiled_coldMid (hcr : plan.hasCallReg = true) :
    LabelAt ir plan (ir.numSlots + 19) (sRunEntry ir (drvInp plan)).cb (sMidEntry ir (drvInp plan)).cb ∧
      ItemsAt (compileX64 ir plan).code (land ir plan) (finalAt ir plan (ir.numSlots + 19)) (midEntryItems (ir.numSlots + 16).toUInt32) := by
  have e : sMidEntry ir (drvInp plan) = ((sRunEntry ir (drvInp plan)).markTargetHere (ir.numSlots + 19).toUInt32).withCb
      fun b => emitX64ColdMidEntry b (ir.numSlots + 16).toUInt32 := by
    unfold sMidEntry midEntryPhase
    exact ite_eq_left (show (drvInp plan).info.hasCallReg = true from hcr)
  have L : LabelAt ir plan (ir.numSlots + 19) (sRunEntry ir (drvInp plan)).cb (sMidEntry ir (drvInp plan)).cb := by
    refine label_phase h (k := 19) (by decide) (by decide) (st_runEntry h) (t_midEntry ir _ hf hk h.small) (r_midEntry ir _ hf hk).tab.cb
      (fun hs hlt => ?_) (inside_late h (st_runEntry h).tab.wf (((r_midEntry ir _ hf hk).tab.cb.trans
        (r_core ir _ hf hk h.small).tab.cb).trans (r_faultTable ir _ hf hk).tab.cb))
    rw [e, withCb_tasks, mark_size]
    exact ⟨rfl, mark_get (tid := (ir.numSlots + 19).toUInt32) hs hlt⟩
  refine ⟨L, items_label h L _ (by rw [e, withCb_cb, markTargetHere_cb, midEntry_items]) fun opc t hm => ?_⟩
  unfold midEntryItems at hm
  simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false, Item.rel.injEq] at hm
  rw [hm.2]
  exact fixed_lt h (by decide)

/-- **The mid-block machinery of a compiled program.** What is left to say is the pc table. -/
theorem compiled_mid (hcr : plan.hasCallReg = true) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler} {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (hS : ServesFaults H)
    (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hn : ir.numSlots < 2 ^ 31) (h0 : 0 < ir.numSlots) {K : Nat → Nat}
    (hT : MidTable ir (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17)) (finalAt ir plan (ir.numSlots + 7)) a.codeBase K) :
    MidImage arch ir H (compileX64 ir plan).code (land ir plan) (coreN ir plan) (ir.numSlots + 16).toUInt32 (ir.numSlots + 17).toUInt32
      (ir.numSlots + 1).toUInt32 (ir.numSlots + 2).toUInt32 (ir.numSlots + 20).toUInt32 (midCfg ir plan) (endPool ir plan).words.size
      (x64FrameBias ir plan.cfg) (lid (coreN ir plan) (midEnd (some (midCfg ir plan)) + 2)) (lid (coreN ir plan) (midEnd (some (midCfg ir plan)) + 2 + 1)) K := by
  have hc : HasCore ir plan := by unfold HasCore; rw [show (drvInp plan).info.hasCallReg = true from hcr, Bool.or_true]
  have I := compiled_coldImage (H := H) h hc hS (hcfg ▸ hgap) himg
  obtain ⟨P, Q⟩ := core_placed h hc
  obtain ⟨c1, c3, c2⟩ := mid_of_listed (midConfig_eq hcr) P Q
  rw [midConfig_eq hcr] at I
  have e : ∀ {k : Nat}, k < 21 → land ir plan (ir.numSlots + k).toUInt32 = finalAt ir plan (ir.numSlots + k) := fun hk' => land_fixed h hk'
  rw [hcfg] at I
  exact {
    abi := hwf
    image := by rw [hcfg]; exact I
    code := c1
    halts := c3
    cases := c2
    slots := rfl
    small := hn
    tabIn := by show land ir plan (ir.numSlots + 7).toUInt32 < _; rw [e (by decide)]; exact (compiled_pcTable h hcr h0).inside
    ovrIn := by show land ir plan (ir.numSlots + 9).toUInt32 < _; rw [e (by decide)]; exact (compiled_overrun h).inside
    table := by
      show MidTable ir _ (land ir plan (ir.numSlots + 17).toUInt32) (land ir plan (ir.numSlots + 7).toUInt32) _ _
      rw [e (by decide), e (by decide)]; exact hT }

end

#trjitt_verify_axioms compiled_coldMid
#trjitt_verify_axioms compiled_mid

end Trjitt.Backend.X64ColdCompiled
