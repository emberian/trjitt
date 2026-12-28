import Trjitt.Backend.X64ColdRepair
import Trjitt.Backend.X64GuardParts

/-!
# From a block's label to its door

`door_of_label`: the host at the label of a block runs the clear of the vector registers whose windows only the block in front could
have left, and is at the block's door. `door_of_front`: coming in from that block it jumps over the clear. Neither moves the guest,
a guest register or memory. `cleared_at`: behind the clear the registers of the mask are zero.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmProofs

section
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {n : Int} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState}

/-- The host between slots, at offset `k` of the image. -/
def Stands (ver : Version) (cfg : AgaveConfig) (env : HostEnv) (HL : HostLayout) (L : X64Site) (top : Nat) (n : Int) (a : X64Arch)
    (ir : PackedIrProg) (plan : MachPlan) (st : PackedIrState) (k : Nat) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  MemInv ver cfg a.profile.feat env HL L top st s ∧ X64Boundary s st n ∧ X64At a.profile.feat env.code.base (compileX64 ir plan).code k s

/-- The emission in front of the clear, and the label behind it. -/
abbrev clearIn (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : EmitState :=
  ((labelSt ir inp i).markTargetHere (inp.block i).startPc).withCb fun b => b.markPc (inp.block i).startPc.toNat

theorem door_eq (hc : clearAt ir (drvInp plan) i ≠ 0) : doorSt ir (drvInp plan) i =
    (clearWindows (clearIn ir (drvInp plan) i) (clearAt ir (drvInp plan) i)).markTargetHere (est ir (drvInp plan) i).allocTarget.2 := by
  unfold doorSt blockOpen
  dsimp only
  rw [ite_eq_right (by simpa using hc)]
  rfl

/-- **From the label.** -/
theorem door_of_label (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    (hg : cfg.enableStackFrameGaps = false) (hb : L.bias ≤ 3968) (hbias : (drvTargets ir (drvInp plan)).frameBias = L.bias)
    (w : Walk (fixedIds ir (drvInp plan)) (doorSt ir (drvInp plan) i) (hot ir (drvInp plan) (i + 1)).1)
    (H : Stands ver cfg env HL L top n a ir plan st (finalAt ir plan ((drvInp plan).block i).startPc.toNat) ms.1) :
    ∃ k mt, StepN a.machine k ms mt ∧ Stands ver cfg env HL L top n a ir plan st (doorAt ir plan i) mt.1 ∧
      ∀ y, xmmLo mt.1 y = if cleared (clearAt ir (drvInp plan) i) [7, 8, 9, 10, 11, 12] y then 0 else xmmLo ms.1 y := by
  by_cases hc : clearAt ir (drvInp plan) i = 0
  · refine ⟨0, ms, .zero _, by rw [door_label h hs hi hc]; exact H, fun y => ?_⟩
    rw [hc]; unfold cleared; simp [clearSlot]
  have LB := compiled_block h hs hi
  have G := door_good h hi w
  have eimg := (compileX64_code ir plan).symm
  have hw : CodeBufFixupsWf (clearIn ir (drvInp plan) i).cb := by
    unfold clearIn; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    exact LB.wf.of_appendBytes (markPc_fixups _ _) (by rw [markPc_bytes]; exact Nat.le_refl _)
  have xD : X64Ext (doorSt ir (drvInp plan) i).cb (compileX64CodeBuf ir plan).1 := ext_compiled h G.wf (w.cb.trans (grew_hot h hi))
  rw [door_eq hc, markTargetHere_cb] at xD
  let hint : X64Xmm.Hint := { invalidate := clearAt ir (drvInp plan) i }
  have er : repairReplay (clearIn ir (drvInp plan) i) hint = clearWindows (clearIn ir (drvInp plan) i) (clearAt ir (drvInp plan) i) := rfl
  obtain ⟨hI, hR, hA⟩ := H
  have eT : (clearIn ir (drvInp plan) i).targets.frameBias = L.bias := by
    rw [← hbias]
    unfold clearIn
    rw [withCb_tasks, markTargetHere_targets]
    have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
      (walk_blockIn ir _ _ i _).trans (walk_labelSt ir _ i)
    rw [w1.targets, (hot_ok ir _ i).targets]
  obtain ⟨k, mt, r1, ⟨q1, q2, q3⟩, W⟩ := sim_repairReplay (F := 0) (a := a) (cfg := cfg) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    (offs := (compileX64CodeBuf ir plan).2) (clearIn ir (drvInp plan) i) hint eT hg (fun h => absurd rfl h) hb (fun f hf => by cases hf)
    ⟨hI, hR, by
      rw [eimg]
      have : (clearIn ir (drvInp plan) i).cb.bytes = (labelSt ir (drvInp plan) i).cb.bytes := by
        unfold clearIn; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb, markPc_bytes]
      rw [this, ← LB.offset]; exact hA⟩ hw (wf_compiled h) (by rw [er]; exact xD)
  refine ⟨k, mt, r1, ⟨q1, q2, ?_⟩, fun y => ?_⟩
  · unfold doorAt; rw [door_eq hc, markTargetHere_cb, ← er, ← eimg]; exact q3
  · rw [W.xmm]; rfl

/-- **From the block in front.** -/
theorem door_of_front (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    (hpro : proIdAt ir (drvInp plan) i = none)
    (A : After ir plan i (doorSt ir (drvInp plan) i))
    (H : Stands ver cfg env HL L top n a ir plan st
      (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (est ir (drvInp plan) i).cb.bytes.size) ms.1) :
    ∃ k mt, StepN a.machine k ms mt ∧ Stands ver cfg env HL L top n a ir plan st (doorAt ir plan i) mt.1 ∧
      ∀ y, xmmLo mt.1 y = xmmLo ms.1 y := by
  by_cases hc : clearAt ir (drvInp plan) i = 0
  · refine ⟨0, ms, .zero _, ?_, fun y => rfl⟩
    unfold doorAt; rw [door_cb ir (drvInp plan) hc, labelSt_eq ir (drvInp plan) hc hpro]; exact H
  have LB := compiled_block h hs hi
  have G := door_good h hi A.walk
  have hok := hot_ok ir (drvInp plan) i
  have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := walk_blockIn ir (drvInp plan) _ i _
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have hc' : (clearAt ir (drvInp plan) i == 0) = false := by simpa using hc
  -- the clear, between the label and the door
  generalize hX : clearWindows (clearIn ir (drvInp plan) i) (clearAt ir (drvInp plan) i) = x
  generalize hid : (est ir (drvInp plan) i).allocTarget.2 = id
  have eD : doorSt ir (drvInp plan) i = x.markTargetHere id := by rw [door_eq hc, hX, hid]
  have eL : (labelSt ir (drvInp plan) i).cb = emitJmpRelaxFixup (est ir (drvInp plan) i).cb id := by
    unfold labelSt blockHead
    rw [hpro]
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rw [X64LayoutProofs.withCb_cb, allocTarget_cb, hid]
  have eS : (labelSt ir (drvInp plan) i).targetOffs.size = (est ir (drvInp plan) i).targetOffs.size + 1 := by
    unfold labelSt blockHead
    rw [hpro]
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rw [withCb_tasks, alloc_size]
  have ex : x.targetOffs.size = (est ir (drvInp plan) i).targetOffs.size + 1 := by
    rw [← hX, clearWindows_tasks]; unfold clearIn; rw [withCb_tasks, mark_size, eS]
  have sD : x.targetOffs.size < 2 ^ 32 := by
    have := (A.walk.small hS1).1; rw [eD, mark_size] at this; exact this
  have skE : (est ir (drvInp plan) i).targets.skip = 0 := by rw [w1.targets, hok.targets]; exact skip_drv ir (drvInp plan)
  have en : id.toNat = (est ir (drvInp plan) i).targetOffs.size := by
    rw [← hid, (allocTarget_facts _).2.2.1, skE, alloc_id (by omega)]
  have GX : CodeBufFixupsWf x.cb := by have := G.wf; rw [eD, markTargetHere_cb] at this; exact this
  have skX : x.targets.skip = 0 := by have := G.skip; rw [eD, markTargetHere_targets] at this; exact this
  have tX : Tidy (est ir (drvInp plan) i).allocTarget.1 (x.markTargetHere id) := by
    rw [← hX]
    unfold clearIn labelSt blockHead
    rw [hpro]
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    infer_instance
  have GE : Good (fixedIds ir (drvInp plan)) (est ir (drvInp plan) i) :=
    w1.good ⟨by omega, by
      have l1 := ((inferInstance : Grew (est ir (drvInp plan) i).cb (emitJmpRelaxFixup (est ir (drvInp plan) i).cb id))).le
      have l2 := ((walk_door ir (drvInp plan) i).cb.trans A.walk.cb).le
      rw [markTargetHere_cb, eL] at l2
      have := hS1.2; omega⟩ (good_hot h (Nat.le_of_lt hi))
  have free : ¬ Pending (x.markTargetHere id) id.toNat := fun hp => by
    rcases tX.pend (by rw [mark_size]; exact sD) (by rw [(allocTarget_facts _).2.1]; exact skE) _ hp with hp | hp
    · have := pending_lt GE ((pending_alloc _ _).mp hp); omega
    · rw [alloc_size] at hp; omega
  rw [eD] at A
  have LL := label_lands h hs hi (x := x) (id := id) (L := []) (by rw [en]; exact Nat.le_refl _) (by omega) skX GX
    List.not_mem_nil (.refl _ _) (by rw [markTargetHere_cb]; exact .refl _) free A
  have eimg := (compileX64_code ir plan).symm
  have gL : Grew (labelSt ir (drvInp plan) i).cb (hot ir (drvInp plan) (i + 1)).1.cb := by
    have g := (walk_door ir (drvInp plan) i).cb
    rw [markTargetHere_cb, eD] at g
    exact g.trans A.walk.cb
  have xL : X64Ext (labelSt ir (drvInp plan) i).cb (compileX64CodeBuf ir plan).1 := ext_compiled h LB.wf (gL.trans (grew_hot h hi))
  rw [eL] at xL
  obtain ⟨hI, hR, hA⟩ := H
  obtain ⟨mt, r1, q1, q2, q3, q4⟩ := sim_jmpRelax (a := a) (cfg := cfg) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    ⟨hI, hR, by rw [eimg]; exact hA⟩ GE.wf (wf_compiled h) h.bytes xL LL.1 (compiled_valid h _ LL.1) (by rw [eimg]; exact LL.2.2)
  refine ⟨1, mt, r1, ⟨q1, q2, ?_⟩, ?_⟩
  · have : doorAt ir plan i = finalAt ir plan id.toNat := by rw [LL.2.1]; unfold doorAt; rw [eD, markTargetHere_cb]
    rw [this, ← eimg]; exact q3
  · intro y; unfold xmmLo; rw [q4.2.2]

end

#trjitt_verify_axioms door_of_label
#trjitt_verify_axioms door_of_front

end Trjitt.Backend.X64BlockRun
