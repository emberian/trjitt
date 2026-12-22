import Trjitt.Backend.X64DriverTail
import Trjitt.Backend.MachPlanSliceProofs

/-!
# The whole driver as one chain

From the prologue to the last byte: the hot loop binds each block's pc label once, the cold loop
each descriptor's label once, and the shared code each helper's label once. `hotW`, `oocW`,
`restW` and the `tail_*` lemmas say which fixed ids each stretch may bind; everything else keeps
its offset to the end.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## `Walk` with fixed labels -/

/-- `t` was reached from `s` by emission that binds, below `B`, only ids in `M`. -/
structure WalkM (B : Nat) (M : Nat → Prop) (s t : EmitState) : Prop where
  cb      : Grew s.cb t.cb
  size    : s.targetOffs.size ≤ t.targetOffs.size
  targets : t.targets = s.targets
  good    : Small t → Good B s → Good B t
  keep    : Small t → Good B s → ∀ i, i < B → ¬ M i → t.targetOffs[i]! = s.targetOffs[i]!
  tasks   : TasksLe s t

theorem Walk.toM {B : Nat} {M : Nat → Prop} {s t : EmitState} (h : Walk B s t) : WalkM B M s t :=
  ⟨h.cb, h.size, h.targets, h.good, fun hS hs i hi _ => h.keep hS hs i hi, h.tasks⟩

theorem WalkM.small {B : Nat} {M : Nat → Prop} {s t : EmitState} (h : WalkM B M s t)
    (ht : Small t) : Small s :=
  ⟨Nat.lt_of_le_of_lt h.size ht.1, Nat.lt_of_le_of_lt h.cb.le ht.2⟩

theorem WalkM.trans {B : Nat} {M : Nat → Prop} {s t u : EmitState} (h₁ : WalkM B M s t)
    (h₂ : WalkM B M t u) : WalkM B M s u where
  cb := h₁.cb.trans h₂.cb
  size := Nat.le_trans h₁.size h₂.size
  targets := h₂.targets.trans h₁.targets
  good := fun hu hs => h₂.good hu (h₁.good (h₂.small hu) hs)
  keep := fun hu hs i hi hm =>
    (h₂.keep hu (h₁.good (h₂.small hu) hs) i hi hm).trans (h₁.keep (h₂.small hu) hs i hi hm)
  tasks := h₁.tasks.trans h₂.tasks

theorem WalkM.mono {B : Nat} {M N : Nat → Prop} {s t : EmitState} (h : WalkM B M s t)
    (hmn : ∀ i, M i → N i) : WalkM B N s t :=
  ⟨h.cb, h.size, h.targets, h.good, fun hS hs i hi hn => h.keep hS hs i hi fun hm => hn (hmn i hm),
    h.tasks⟩

theorem small_mark {st : EmitState} {tid : UInt32} (h : Small (st.markTargetHere tid)) :
    Small st := by
  unfold Small at h ⊢; rwa [mark_size, markTargetHere_cb] at h

theorem walkM_mark {B : Nat} {M : Nat → Prop} (st : EmitState) (tid : UInt32)
    (hm : M tid.toNat) : WalkM B M st (st.markTargetHere tid) where
  cb := by rw [markTargetHere_cb]; exact Grew.refl _
  size := by rw [mark_size]; exact Nat.le_refl _
  targets := markTargetHere_targets _ _
  good := fun hS hs => hs.mark (small_mark hS).2 tid
  keep := fun _ hs i _ hn => by
    rw [mark_offs _ _ hs.skip, set!_get!_ne _ (fun h => hn (by rw [← h]; exact hm))]
  tasks := by
    obtain ⟨_, t2, t3, t4, t5, t6⟩ := mark_tasks st tid
    exact .of_eq t2 t5 t3 t4 t6

theorem walkM_label (B : Nat) (st : EmitState) (tid : UInt32) :
    WalkM B (· = tid.toNat) st (st.markTargetHere tid) := walkM_mark st tid rfl

/-- The offset a mark binds. -/
theorem mark_get {st : EmitState} {tid : UInt32} (hs : st.targets.skip = 0)
    (hi : tid.toNat < st.targetOffs.size) :
    (st.markTargetHere tid).targetOffs[tid.toNat]! = st.cb.bytes.size.toUInt32 := by
  rw [mark_offs _ _ hs, set!_get!_eq _ hi]

section Chain

variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-! ## Hot blocks -/

/-- The vector state block `i` clears on entry. -/
def clearAt (i : Nat) : UInt16 := (X64Xmm.hint (drvXmm ir inp) (inp.block i).startPc.toNat).incoming

/-- The state `emitX64Block` is entered with for block `i`. -/
def est (i : Nat) : EmitState := blockIn ir inp i (hot ir inp i).1

/-- The state block `i`'s pc label is bound in. It is `est i` unless the block clears vector
    state on entry, when the jump over the clear is in front of the label. -/
def labelSt (i : Nat) : EmitState := blockHead (est ir inp i) (clearAt ir inp i)

theorem labelSt_eq {i : Nat} (h : clearAt ir inp i = 0) : labelSt ir inp i = est ir inp i := by
  unfold labelSt blockHead; rw [h]; rfl

theorem walk_blockIn (B i : Nat) (s : EmitState) : Walk B s (blockIn ir inp i s) := by
  unfold blockIn; infer_instance

/-- Facts about a state of the hot loop that need no size bound. -/
structure HotOk (s : EmitState) (body : Option UInt32) : Prop where
  targets : s.targets = drvTargets ir inp
  base    : fixedIds ir inp ≤ s.targetOffs.size
  body    : ∀ id, body = some id → Small s → DynId (fixedIds ir inp) s id

/-- The id an allocation hands out is dynamic, from the size facts alone. -/
theorem dynId_alloc {s t : EmitState} (hT : s.targets = drvTargets ir inp)
    (hb : fixedIds ir inp ≤ s.targetOffs.size) (hle : s.targetOffs.size < t.targetOffs.size)
    (hS : Small t) : DynId (fixedIds ir inp) t s.allocTarget.2 := by
  obtain ⟨_, _, h3, _⟩ := allocTarget_facts s
  have hn : s.allocTarget.2.toNat = s.targetOffs.size := by
    rw [h3, hT, skip_drv, Nat.add_zero]
    exact toUInt32_toNat_of_lt (Nat.lt_trans hle hS.1)
  exact ⟨by rw [hn]; exact hb, by rw [hn]; exact hle⟩

theorem alloc_size (s : EmitState) : s.allocTarget.1.targetOffs.size = s.targetOffs.size + 1 := by
  rw [(allocTarget_facts s).1, Array.size_push]

/-- Block `i` behind its label binds only ids it allocated. -/
theorem walk_block (i : Nat) (h : HotOk ir inp (hot ir inp i).1 (hot ir inp i).2) :
    Walk (fixedIds ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (hot ir inp (i + 1)).1 := by
  have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
  have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) := walk_blockHead _ _
  have hT : (est ir inp i).targets = drvTargets ir inp := w1.targets.trans h.targets
  have hsz : (hot ir inp i).1.targetOffs.size ≤ (labelSt ir inp i).targetOffs.size :=
    Nat.le_trans w1.size w2.size
  change Walk _ _ (hotNext ir inp i (hot ir inp i)).1
  unfold hotNext
  dsimp only
  rw [emitX64Block_split]
  have hbody : BodyAt (fixedIds ir inp)
      ((labelSt ir inp i).markTargetHere (inp.block i).startPc) (hot ir inp i).2 := by
    intro id hid hS _
    have hS' := small_mark hS
    exact (h.body id hid ((w1.trans w2).small hS')).mono (by rw [mark_size]; exact hsz)
  have hopen : Walk (fixedIds ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (blockOpen (est ir inp i) (clearAt ir inp i) (inp.block i).startPc) := by
    unfold blockOpen
    dsimp only
    cases hc : clearAt ir inp i == 0 with
    | true => simp only [↓reduceIte, labelSt]; infer_instance
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hd : DynAt (fixedIds ir inp)
          ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
          (est ir inp i).allocTarget.2 := by
        refine ⟨fun hS _ => ?_⟩
        refine dynId_alloc ir inp hT (Nat.le_trans h.base w1.size) ?_ hS
        rw [mark_size]
        unfold labelSt blockHead
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [withCb_tasks, alloc_size]; omega
      haveI := hd.all
      change Walk _ _ ((clearWindows (((labelSt ir inp i).markTargetHere _).withCb _) _).markTargetHere _)
      infer_instance
  exact walk_blockRest (h := hopen) ir _ _ _ _ _ _ _ _ _ _ _ hbody

theorem hotStart_ok : HotOk ir inp (hotStart ir inp) none where
  targets := rfl
  base := by
    change _ ≤ (Array.replicate (fixedIds ir inp) (0 : UInt32)).size
    rw [Array.size_replicate]; exact Nat.le_refl _
  body := fun _ h => by cases h

theorem hot_ok : ∀ i, HotOk ir inp (hot ir inp i).1 (hot ir inp i).2
  | 0 => hotStart_ok ir inp
  | i + 1 => by
    have h := hot_ok i
    have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
    have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) := walk_blockHead _ _
    have w3 := walk_block ir inp i h
    have hle : (est ir inp i).targetOffs.size ≤ (hot ir inp (i + 1)).1.targetOffs.size := by
      have := w3.size; rw [mark_size] at this; exact Nat.le_trans w2.size this
    refine ⟨?_, Nat.le_trans h.base (Nat.le_trans w1.size hle), fun id hid hS => ?_⟩
    · rw [w3.targets, markTargetHere_targets, w2.targets, w1.targets, h.targets]
    · change (routeAt ir inp i (hot ir inp i).1).map Prod.fst = some id at hid
      unfold routeAt at hid
      unfold est blockIn at hle
      split at hid
      · rename_i hr
        cases hid
        simp only [hr, ↓reduceIte] at hle
        exact dynId_alloc ir inp h.targets h.base (by rw [alloc_size] at hle; exact hle) hS
      · cases hid

/-- One block binds its own pc label and nothing else below `fixedIds`. -/
theorem walkM_block (i : Nat) :
    WalkM (fixedIds ir inp) (· = (inp.block i).startPc.toNat) (hot ir inp i).1
      (hot ir inp (i + 1)).1 :=
  (((walk_blockIn ir inp _ i _).trans (walk_blockHead _ _)).toM.trans
    (walkM_label _ _ _)).trans (walk_block ir inp i (hot_ok ir inp i)).toM

/-- The blocks from `i` up to `j` bind only their own pc labels. -/
theorem hotW (i : Nat) : ∀ d, WalkM (fixedIds ir inp)
    (fun t => ∃ k, i ≤ k ∧ k < i + d ∧ t = (inp.block k).startPc.toNat) (hot ir inp i).1
      (hot ir inp (i + d)).1
  | 0 => (Walk.refl _ _).toM
  | d + 1 => ((hotW i d).mono fun t ⟨k, h1, h2, h3⟩ => ⟨k, h1, by omega, h3⟩).trans
      ((walkM_block ir inp (i + d)).mono fun t ht => ⟨i + d, by omega, by omega, ht⟩)

theorem hotStart_good (hS : Small (hotStart ir inp)) :
    Good (fixedIds ir inp) (hotStart ir inp) := by
  have hg : Grew (CodeBuf.emptyWithCapacity 0 0 0) (hotStart ir inp).cb := by
    unfold hotStart; dsimp only; infer_instance
  have ho : (hotStart ir inp).targetOffs = Array.replicate (fixedIds ir inp) 0 := rfl
  have noStub : ∀ (k : SharedStub) (v : UInt32), (hotStart ir inp).sharedStubs[k]? ≠ some v := fun k v hv => by
    change (({} : Std.HashMap SharedStub UInt32))[k]? = some v at hv
    rw [Std.HashMap.getElem?_empty] at hv
    cases hv
  refine ⟨rfl, (hotStart_ok ir inp).base, (hg.ext hS.2 (CodeBufFixupsWf.emptyWithCapacity 0 0 0)).2,
    fun i hi => ?_, ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun k v hv => ?_, List.Pairwise.nil,
      List.Pairwise.nil, fun e he => absurd he (Array.not_mem_empty e), fun k _ v hv => absurd hv (noStub k v),
      fun k v hv => absurd hv (noStub k v), fun k v hv => absurd hv (noStub k v)⟩⟩
  · rw [ho, Array.size_replicate] at hi
    rw [ho, getElem!_pos _ i (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate]
    exact valid_zero _
  · exact absurd hd (Array.not_mem_empty d)
  · exact absurd hd (Array.not_mem_empty d)
  · exact absurd hd (Array.not_mem_empty d)
  · exact absurd hv (noStub k v)

/-! ## Cold descriptors and stubs -/

theorem deoptW : Walk (fixedIds ir inp) (sHot ir inp) (sDeopt ir inp) := walk_deoptPhase _ ir inp _

/-- One descriptor binds its own label and nothing else below `fixedIds`. -/
theorem walkM_ooc (i : Nat) : WalkM (fixedIds ir inp) (· = (oocId ir inp i).toNat)
    (sOoc ir inp i) (sOoc ir inp (i + 1)) :=
  (walkM_label _ _ _).trans (walk_emitX64ColdOocDesc _ ir inp.info _ _ _).toM

theorem oocW (i : Nat) : ∀ d, WalkM (fixedIds ir inp)
    (fun t => ∃ k, i ≤ k ∧ k < i + d ∧ t = (oocId ir inp k).toNat) (sOoc ir inp i)
      (sOoc ir inp (i + d))
  | 0 => (Walk.refl _ _).toM
  | d + 1 => ((oocW i d).mono fun t ⟨k, h1, h2, h3⟩ => ⟨k, h1, by omega, h3⟩).trans
      ((walkM_ooc ir inp (i + d)).mono fun t ht => ⟨i + d, by omega, by omega, ht⟩)

/-- Behind the descriptors, up to the trap stubs, only the depth-fault label is bound. -/
theorem exitW : WalkM (fixedIds ir inp) (· = (drvTargets ir inp).directDepthFault.toNat)
    (sOoc ir inp inp.info.coldOocDescs.size) (sExit ir inp) := by
  have h1 := (walk_midPhase (fixedIds ir inp) ir inp (sOoc ir inp inp.info.coldOocDescs.size)).trans
    (walk_sharedStubs _ ir inp (sMid ir inp).1)
  have h2 : Walk (fixedIds ir inp)
      (((sMid ir inp).1.sharedStubs.toList.foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s)
        (sMid ir inp).1).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
    unfold sShared sharedPhase; dsimp only; infer_instance
  exact ((h1.toM.trans (walkM_label _ _ _)).trans h2.toM).trans (walk_exitPhase _ ir inp _).toM

/-- The same, up to the shared code. -/
theorem restW : WalkM (fixedIds ir inp) (· = (drvTargets ir inp).directDepthFault.toNat)
    (sOoc ir inp inp.info.coldOocDescs.size) (sFault ir inp) :=
  (exitW ir inp).trans (walk_faultPhase _ ir inp _).toM

/-- Every phase in front of the shared code. -/
theorem frontW : WalkM (fixedIds ir inp) (fun _ => True) (hotStart ir inp) (sFault ir inp) := by
  have h1 := (hotW ir inp 0 inp.headers.size).mono (N := fun _ => True) fun _ _ => trivial
  have h2 := (oocW ir inp 0 inp.info.coldOocDescs.size).mono (N := fun _ => True) fun _ _ => trivial
  rw [Nat.zero_add] at h1 h2
  exact ((h1.trans (deoptW ir inp).toM).trans h2).trans
    ((restW ir inp).mono fun _ _ => trivial)

end Chain

#trjitt_verify_axioms walk_block
#trjitt_verify_axioms hot_ok
#trjitt_verify_axioms hotW
#trjitt_verify_axioms hotStart_good
#trjitt_verify_axioms oocW
#trjitt_verify_axioms exitW
#trjitt_verify_axioms restW
#trjitt_verify_axioms frontW

end Trjitt.Backend.X64DriverTotal
