import Trjitt.Backend.X64NativeEmit
import Trjitt.Backend.X64ReturnSites

/-!
# Where the slot-by-slot copy of a block lies in the final buffer

`placed_ooc` is `placed_block` for a cold descriptor. `Upto` is what holds between a state of the copy and its end, and `Upto.label`: a
label the copy allocated and bound keeps the offset it was bound at.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ReturnSites

variable {ir : PackedIrProg} {plan : MachPlan} {j : Nat}

/-- The state behind the label of descriptor `j`. -/
abbrev copyS0 (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : EmitState :=
  (sOoc ir (drvInp plan) j).markTargetHere (oocId ir (drvInp plan) j)

/-- The state behind descriptor `j`. -/
abbrev copyS1 (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : EmitState := sOoc ir (drvInp plan) (j + 1)

theorem copy_walk (B : Nat) : Walk B (copyS0 ir plan j) (copyS1 ir plan j) := walk_emitX64ColdOocDesc B ir (drvInp plan).info _ _ _

/-- A guest label bound in front of the descriptors is final. -/
theorem ooc_bound (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hj : j < plan.coldOocDescs.size) (tgt : Nat)
    (hne : (copyS0 ir plan j).targetOffs[jumpId ir tgt]! ≠ 0) :
    (compileX64CodeBuf ir plan).2[jumpId ir tgt]! = (copyS0 ir plan j).targetOffs[jumpId ir tgt]! := by
  have hfi := fixedIds_lt h
  have hj' : j ≤ (drvInp plan).info.coldOocDescs.size := Nat.le_of_lt hj
  have hid : jumpId ir tgt < fixedIds ir (drvInp plan) := by unfold jumpId fixedIds; split <;> omega
  have hlow : jumpId ir tgt < ir.numSlots + 20 := by unfold jumpId; split <;> omega
  have hD : Small (sDeopt ir (drvInp plan)) := small_ooc h (i := 0) (Nat.zero_le _)
  have gH := good_hot h (Nat.le_refl (drvInp plan).headers.size)
  have gO := good_ooc h hj'
  have h1 := oocW ir (drvInp plan) 0 j
  rw [Nat.zero_add] at h1
  have e : (copyS0 ir plan j).targetOffs[jumpId ir tgt]! = (sHot ir (drvInp plan)).targetOffs[jumpId ir tgt]! := by
    rw [mark_offs _ _ gO.skip, set!_get!_ne _ (by rw [oocId_toNat ir _ hfi hj]; omega),
      h1.keep (small_ooc h hj') (good_ooc h (Nat.zero_le _)) _ hid (fun ⟨k, _, hk, ek⟩ => by
        rw [oocId_toNat ir _ hfi (by omega)] at ek; omega)]
    exact (deoptW ir (drvInp plan)).keep hD gH _ hid
  rw [e] at hne ⊢
  have h0 := hotW ir (drvInp plan) 0 (drvInp plan).headers.size
  rw [Nat.zero_add] at h0
  have hS0 := small_hot h (Nat.le_refl (drvInp plan).headers.size)
  have hbound : ∃ k, 0 ≤ k ∧ k < (drvInp plan).headers.size ∧ jumpId ir tgt = ((drvInp plan).block k).startPc.toNat :=
    Classical.byContradiction fun hno => hne (by
      show (hot ir (drvInp plan) (drvInp plan).headers.size).1.targetOffs[jumpId ir tgt]! = 0
      rw [h0.keep hS0 (hotStart_good ir _ (h0.small hS0)) _ hid hno]
      exact hotStart_get ir _ _)
  obtain ⟨k, _, hk, ek⟩ := hbound
  have hkn := hs.lt k hk
  have hend := hot_keep h (Nat.le_refl (drvInp plan).headers.size) hid (fun j h1 h2 _ => by omega) (by omega) (by omega) (not_at_lt (by omega))
  rw [final_get (Or.inr (by rw [hend]; exact hne)), hend]; rfl

/-- **The emission of descriptor `j` lies in the final buffer.** -/
theorem placed_ooc (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hj : j < plan.coldOocDescs.size) :
    Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (copyS0 ir plan j) (copyS1 ir plan j) := by
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have w := copy_walk (ir := ir) (plan := plan) (j := j) (fixedIds ir (drvInp plan))
  have hS := small_ooc h hj'
  have hG := (good_ooc h (Nat.le_of_lt hj)).mark (small_mark (w.small hS)).2 (oocId ir (drvInp plan) j)
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  have h7 := restW ir (drvInp plan)
  refine ⟨hG, by rw [markTargetHere_targets]; exact X64ColdOoc.sOoc_targets ir _ j, hS, ext_compiled h (w.good hS hG).wf (grew_ooc h hj'),
    Nat.le_trans h5.size h7.size, h.bytes, fun tgt => ?_, fun s h0 h1 => ?_⟩
  · have e := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl tgt
    obtain ⟨j1, j2, j3⟩ := compiled_jump h tgt
    refine ⟨?_, by rw [e]; exact j1, by rw [e]; exact j2, by rw [e]; exact j3, by rw [e]; exact ooc_bound h hs hj tgt⟩
    rw [e]; unfold jumpId fixedIds; split <;> omega
  · exact inside_before h (h0.good (h1.small hS) hG).wf ((h1.cb.trans (h5.cb.trans h7.cb)).trans (fault_to_ooc h))

/-- The stubs the copy asks for are emitted. -/
theorem copy_tasks (hj : j < plan.coldOocDescs.size) : TasksLe (copyS1 ir plan j) (sExit ir (drvInp plan)) := by
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  exact h5.tasks.trans (exitW ir (drvInp plan)).tasks

/-- What holds from a state of the copy to its end, when the labels `L` are still to be bound. -/
structure Upto (ir : PackedIrProg) (plan : MachPlan) (j : Nat) (L : List Nat) (s : EmitState) : Prop where
  leaves : Leaves L s (copyS1 ir plan j)
  tidy   : Tidy s (copyS1 ir plan j)
  walk   : Walk (fixedIds ir (drvInp plan)) s (copyS1 ir plan j)

theorem Upto.back {L : List Nat} {s t : EmitState} (h : Upto ir plan j L t) (h1 : Leaves L s t) (h2 : Tidy s t) (h3 : Walk (fixedIds ir (drvInp plan)) s t) :
    Upto ir plan j L s := ⟨h1.trans h.leaves, h2.trans h.tidy, h3.trans h.walk⟩

theorem Upto.mono {L M : List Nat} {s : EmitState} (h : Upto ir plan j L s) (hl : ∀ i ∈ L, i ∈ M) : Upto ir plan j M s :=
  ⟨h.leaves.mono hl, h.tidy, h.walk⟩

/-- **A label the copy bound lands where it was bound**: `x` is the state it is bound in, and nothing waits for it. -/
theorem Upto.label (h : DriverFits ir plan) (hj : j < plan.coldOocDescs.size) {L : List Nat} {x : EmitState} {id : UInt32}
    (U : Upto ir plan j L (x.markTargetHere id)) (hB : fixedIds ir (drvInp plan) ≤ id.toNat) (hid : id.toNat < x.targetOffs.size) (hL : id.toNat ∉ L)
    (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb) (hp : ¬ StubId (x.markTargetHere id) id.toNat) :
    finalAt ir plan id.toNat = offAt ir plan x := by
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have hfi := fixedIds_lt h
  have hS := small_ooc h hj'
  have hskm : (x.markTargetHere id).targets.skip = 0 := by rw [markTargetHere_targets]; exact hsk
  have k1 : (copyS1 ir plan j).targetOffs[id.toNat]! = x.cb.bytes.size.toUInt32 := by
    rw [U.leaves.keep hS.1 hskm _ (by rw [mark_size]; exact hid) hL, mark_get hsk hid]
  have z1 : id.toNat < (copyS1 ir plan j).targetOffs.size := by have := U.leaves.size; rw [mark_size] at this; omega
  have rest : ∀ d, j + 1 + d ≤ plan.coldOocDescs.size →
      (sOoc ir (drvInp plan) (j + 1 + d)).targetOffs[id.toNat]! = x.cb.bytes.size.toUInt32 ∧
      id.toNat < (sOoc ir (drvInp plan) (j + 1 + d)).targetOffs.size ∧ (sOoc ir (drvInp plan) (j + 1 + d)).targets.skip = 0 ∧
      Tidy (copyS1 ir plan j) (sOoc ir (drvInp plan) (j + 1 + d)) := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨k1, z1, (good_ooc h hj').skip, .refl _⟩
    | succ d ih =>
      intro hd
      obtain ⟨x1, x2, x3, x4⟩ := ih (by omega)
      have L := leaves_desc ir (drvInp plan).info (sOoc ir (drvInp plan) (j + 1 + d)) (drvInp plan).info.coldOocDescs[j + 1 + d]!
        (oocId ir (drvInp plan) (j + 1 + d))
      have hSj := small_ooc h (i := j + 1 + d + 1) hd
      refine ⟨?_, Nat.lt_of_lt_of_le x2 L.size, by have := L.targets; exact (congrArg (·.skip) this).trans x3, x4.trans (tidy_desc ..)⟩
      rw [← x1]
      refine L.keep hSj.1 x3 _ x2 fun hx => ?_
      rw [List.mem_singleton, oocId_toNat ir _ hfi (show j + 1 + d < (drvInp plan).info.coldOocDescs.size from hd)] at hx
      unfold fixedIds at hB
      have : (drvInp plan).info.coldOocDescs.size = plan.coldOocDescs.size := rfl
      omega
  obtain ⟨x1, x2, x3, x4⟩ := rest (plan.coldOocDescs.size - (j + 1)) (by omega)
  rw [Nat.add_sub_cancel' hj] at x1 x2 x3 x4
  obtain ⟨m1, m2⟩ := mid_tasks ir (drvInp plan) (sOoc ir (drvInp plan) plan.coldOocDescs.size)
  have m1' : (sMid ir (drvInp plan)).1.targetOffs = (sOoc ir (drvInp plan) plan.coldOocDescs.size).targetOffs := m1
  have iM : id.toNat < (sMid ir (drvInp plan)).1.targetOffs.size := by rw [m1']; exact x2
  have hno : ¬ StubId (sMid ir (drvInp plan)).1 id.toNat := fun hx => by
    have hx := (m2 _).mp hx
    rcases (U.tidy.trans x4).stubs (small_ooc h (Nat.le_refl _)).1 hskm _ hx with hy | hy
    · exact hp hy
    · rw [mark_size] at hy; omega
  have hF : (sMid ir (drvInp plan)).1.targetOffs.size ≤ (sFault ir (drvInp plan)).targetOffs.size := by
    rw [m1']; exact (restW ir (drvInp plan)).size
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  have g1 : Grew x.cb (copyS1 ir plan j).cb := by have := U.walk.cb; rwa [markTargetHere_cb] at this
  have L1 := label_front h hw g1 (h5.cb.trans (restW ir (drvInp plan)).cb) (Nat.lt_of_lt_of_le iM hF)
    (by unfold fixedIds at hB; omega) (dyn_not_tail hB) (by rw [stubs_keep h hB iM hno, m1', x1])
  unfold finalAt offAt; rw [L1.offset]

/-- A label just allocated belongs to no stub. -/
theorem fresh_stub {B : Nat} {u t : EmitState} (g : Good B u) (w : Tidy u.allocTarget.1 t) (hS : t.targetOffs.size < 2 ^ 32) :
    u.allocTarget.2.toNat = u.targetOffs.size ∧ ¬ StubId t u.allocTarget.2.toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := allocTarget_facts u
  have z := w.size
  rw [h1, Array.size_push] at z
  have e : u.allocTarget.2.toNat = u.targetOffs.size := by rw [h3, g.skip, alloc_id (by omega)]
  refine ⟨e, fun hp => ?_⟩
  rcases w.stubs hS (by rw [h2]; exact g.skip) _ hp with hp | hp
  · have hq : StubId u u.allocTarget.2.toNat := by unfold StubId at hp ⊢; rwa [h5, h6, h7] at hp
    have := stubId_dyn g hq
    omega
  · rw [h1, Array.size_push] at hp; omega

/-- The id of a trap stub. -/
theorem fault_id (s : EmitState) (pc : UInt32) (r : Nat) (e : ExitCode) (l k : UInt8) (hk : s.targets.skip = 0)
    (hS : (s.allocFaultStub pc r e l k).1.targetOffs.size < 2 ^ 32) :
    (s.allocFaultStub pc r e l k).2.toNat = s.targetOffs.size ∧ (s.allocFaultStub pc r e l k).1.targetOffs.size = s.targetOffs.size + 1 := by
  rcases s with ⟨⟨T, o, a1, a2, a3, a4, a5, a6, a7, a8⟩, b⟩
  have h1 : ((EmitState.mk ⟨T, o, a1, a2, a3, a4, a5, a6, a7, a8⟩ b).allocFaultStub pc r e l k).1.targetOffs = o.push 0 := rfl
  rw [h1, Array.size_push] at hS ⊢
  have hk : T.skip = 0 := hk
  refine ⟨?_, rfl⟩
  show (o.size + T.skip).toUInt32.toNat = o.size
  rw [hk]; exact alloc_id hS

#trjitt_verify_axioms placed_ooc
#trjitt_verify_axioms Upto.label

end Trjitt.Backend.X64Native
