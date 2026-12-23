import Trjitt.Backend.X64NativeEmit
import Trjitt.Backend.X64ReturnSites
import Trjitt.Backend.X64OocPlace

/-!
# Where the slot-by-slot copy of a block lies in the final buffer

`Upto` is what holds between a state of the copy and its end, and `Upto.label`: a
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

#trjitt_verify_axioms Upto.label

end Trjitt.Backend.X64Native
