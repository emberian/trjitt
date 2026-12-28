import Trjitt.Backend.X64PlanDefs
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
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-- The state `emitX64Block` is entered with for block `i`. -/
def est (i : Nat) : EmitState := blockIn ir inp i (hot ir inp i).1

/-- The state block `i`'s pc label is bound in. It is `est i` unless the block clears vector
    state on entry or a prologue is in front of it. -/
def labelSt (i : Nat) : EmitState :=
  blockHead ir (hotPlan inp) (est ir inp i) (clearAt ir inp i) (inp.block i).startPc (proIdAt ir inp i)

theorem labelSt_eq {i : Nat} (h : clearAt ir inp i = 0) (hp : proIdAt ir inp i = none) :
    labelSt ir inp i = est ir inp i := by
  unfold labelSt blockHead; rw [h, hp]; rfl

theorem walk_blockIn (B i : Nat) (s : EmitState) : Walk B s (blockIn ir inp i s) := by
  unfold blockIn; infer_instance

/-- Facts about a state of the hot loop that need no size bound. -/
structure HotOk (s : EmitState) (body : Option UInt32) : Prop where
  targets  : s.targets = drvTargets ir inp
  doorBase : doorBound ir inp ≤ s.targetOffs.size
  bodyDoor : ∀ id, body = some id → Small s → DynId (doorBound ir inp) s id

variable {ir inp} in
theorem HotOk.proBase {s : EmitState} {body : Option UInt32} (h : HotOk ir inp s body) :
    proBound ir inp ≤ s.targetOffs.size := by
  have := h.doorBase; unfold doorBound at this; omega

variable {ir inp} in
theorem HotOk.bodyPro {s : EmitState} {body : Option UInt32} (h : HotOk ir inp s body) :
    ∀ id, body = some id → Small s → DynId (proBound ir inp) s id := fun id hb hS => by
  have h1 := h.bodyDoor id hb hS
  have hle : proBound ir inp ≤ doorBound ir inp := by unfold doorBound; omega
  exact ⟨Nat.le_trans hle h1.1, h1.2⟩

variable {ir inp} in
theorem HotOk.base {s : EmitState} {body : Option UInt32} (h : HotOk ir inp s body) :
    fixedIds ir inp ≤ s.targetOffs.size := by
  have := h.proBase; unfold proBound at this; omega

variable {ir inp} in
theorem HotOk.body {s : EmitState} {body : Option UInt32} (h : HotOk ir inp s body) (id : UInt32) (hid : body = some id)
    (hS : Small s) : DynId (fixedIds ir inp) s id :=
  let ⟨h1, h2⟩ := h.bodyPro id hid hS; ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩

/-- What `proIdAt` answers for block `i`: the entry of the map at the block's first slot. -/
theorem proIdAt_some {i : Nat} {pid : UInt32} (hp : proIdAt ir inp i = some pid) :
    inp.headers[i]!.startPc.toNat < (drvPro ir inp).1.size ∧ pid ≠ 0xFFFFFFFF ∧
      (drvPro ir inp).1[inp.headers[i]!.startPc.toNat]! = pid := by
  unfold proIdAt X64DirectPro.proIdAt at hp
  dsimp only at hp
  split at hp
  · rename_i hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    injection hp with hp
    exact ⟨of_decide_eq_true h1, hp ▸ bne_iff_ne.mp h2, hp⟩
  · cases hp

/-- Prologue ids lie behind the fixed ones. -/
theorem proId_range (hfit : fixedIds ir inp + (drvPro ir inp).2 < 2 ^ 32) {i : Nat} {pid : UInt32} (hp : proIdAt ir inp i = some pid) :
    fixedIds ir inp ≤ pid.toNat ∧ pid.toNat < proBound ir inp := by
  have hok := X64DirectPro.buildDirectProMap_ok ir inp.headers (fixedIds ir inp) hfit
  have hsz : (drvPro ir inp).1.size = ir.numSlots := hok.1
  obtain ⟨h1, h2, h3⟩ := proIdAt_some ir inp hp
  have h4 := hok.2.2.1 _ (hsz ▸ h1) (fun e => h2 (h3.symm.trans e))
  exact h3 ▸ h4

/-- Every prologue id lies in `[fixedIds, proBound)`. -/
theorem proIdAt_dyn {s : EmitState} {i : Nat} {pid : UInt32}
    (hbase : proBound ir inp ≤ s.targetOffs.size) (hp : proIdAt ir inp i = some pid) :
    DynAt (fixedIds ir inp) s pid := by
  refine ⟨fun hS _ => ?_⟩
  have hfit : fixedIds ir inp + (drvPro ir inp).2 < 2 ^ 32 := by
    have := hS.1; unfold proBound at hbase; omega
  have h := proId_range ir inp hfit hp
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hbase⟩

/-- The id an allocation hands out is dynamic above any `B ≤ s.targetOffs.size`. -/
theorem dynId_alloc_ge {B : Nat} {s t : EmitState} (hT : s.targets = drvTargets ir inp)
    (hb : B ≤ s.targetOffs.size) (hle : s.targetOffs.size < t.targetOffs.size)
    (hS : Small t) : DynId B t s.allocTarget.2 := by
  obtain ⟨_, _, h3, _⟩ := allocTarget_facts s
  have hn : s.allocTarget.2.toNat = s.targetOffs.size := by
    rw [h3, hT, skip_drv, Nat.add_zero]
    exact toUInt32_toNat_of_lt (Nat.lt_trans hle hS.1)
  exact ⟨by rw [hn]; exact hb, by rw [hn]; exact hle⟩

/-- The id an allocation hands out is dynamic, from the size facts alone. -/
theorem dynId_alloc {s t : EmitState} (hT : s.targets = drvTargets ir inp)
    (hb : fixedIds ir inp ≤ s.targetOffs.size) (hle : s.targetOffs.size < t.targetOffs.size)
    (hS : Small t) : DynId (fixedIds ir inp) t s.allocTarget.2 :=
  dynId_alloc_ge ir inp hT hb hle hS

theorem alloc_size (s : EmitState) : s.allocTarget.1.targetOffs.size = s.targetOffs.size + 1 := by
  rw [(allocTarget_facts s).1, Array.size_push]

/-- Block `i` behind its label binds only ids it allocated. -/
theorem walk_block (i : Nat) (h : HotOk ir inp (hot ir inp i).1 (hot ir inp i).2) :
    Walk (fixedIds ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (hot ir inp (i + 1)).1 := by
  have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
  have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) :=
    walk_blockHead ir (hotPlan inp) _ _ _ _ fun pid hp =>
      proIdAt_dyn ir inp (Nat.le_trans h.proBase w1.size) hp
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
      (blockOpen ir (hotPlan inp) (est ir inp i) (clearAt ir inp i) (inp.block i).startPc (proIdAt ir inp i)) := by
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
        cases proIdAt ir inp i <;> simp only [withCb_tasks, mark_size, alloc_size] <;> omega
      haveI := hd.all
      change Walk _ _ ((clearWindows (((labelSt ir inp i).markTargetHere _).withCb _) _).markTargetHere _)
      infer_instance
  exact walk_blockRest (h := hopen) ir _ _ _ _ _ _ _ _ _ hbody

theorem hotStart_ok : HotOk ir inp (hotStart ir inp) none where
  targets := rfl
  doorBase := by
    change _ ≤ (Array.replicate (doorBound ir inp) (0 : UInt32)).size
    rw [Array.size_replicate]; exact Nat.le_refl _
  bodyDoor := fun _ h => by cases h

theorem hot_ok : ∀ i, HotOk ir inp (hot ir inp i).1 (hot ir inp i).2
  | 0 => hotStart_ok ir inp
  | i + 1 => by
    have h := hot_ok i
    have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
    have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) :=
      walk_blockHead ir (hotPlan inp) _ _ _ _ fun pid hp =>
        proIdAt_dyn ir inp (Nat.le_trans h.proBase w1.size) hp
    have w3 := walk_block ir inp i h
    have hle : (est ir inp i).targetOffs.size ≤ (hot ir inp (i + 1)).1.targetOffs.size := by
      have := w3.size; rw [mark_size] at this; exact Nat.le_trans w2.size this
    refine ⟨?_, Nat.le_trans h.doorBase (Nat.le_trans w1.size hle), fun id hid hS => ?_⟩
    · rw [w3.targets, markTargetHere_targets, w2.targets, w1.targets, h.targets]
    · change (routeAt ir inp i (hot ir inp i).1).map Prod.fst = some id at hid
      unfold routeAt at hid
      unfold est blockIn at hle
      split at hid
      · rename_i hr
        cases hid
        simp only [hr, ↓reduceIte] at hle
        exact dynId_alloc_ge ir inp h.targets h.doorBase (by rw [alloc_size] at hle; exact hle) hS
      · cases hid

theorem walk_labelSt (i : Nat) : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) :=
  walk_blockHead ir (hotPlan inp) _ _ _ _ fun pid hp =>
    proIdAt_dyn ir inp (Nat.le_trans (hot_ok ir inp i).proBase (walk_blockIn ir inp 0 i _).size) hp

/-- One block binds its own pc label and nothing else below `fixedIds`. -/
theorem walkM_block (i : Nat) :
    WalkM (fixedIds ir inp) (· = (inp.block i).startPc.toNat) (hot ir inp i).1
      (hot ir inp (i + 1)).1 :=
  (((walk_blockIn ir inp _ i _).trans (walk_labelSt ir inp i)).toM.trans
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
  have ho : (hotStart ir inp).targetOffs = Array.replicate (doorBound ir inp) 0 := rfl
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

/-! ## Cold deopts, doors and stubs -/

theorem deoptW : Walk (fixedIds ir inp) (sHot ir inp) (sDeopt ir inp) := walk_deoptPhase _ ir inp _

/-- Behind the deopt slices, up to the trap stubs, only the depth-fault label is bound. -/
theorem doorBound_le_sMid : doorBound ir inp ≤ (sMid ir inp).1.targetOffs.size := by
  have h1 := (hot_ok ir inp inp.headers.size).doorBase
  have h2 := (deoptW ir inp).size
  have h3 := (walk_midPhase 0 ir inp (sDeopt ir inp)).size
  unfold sHot at h2; unfold sMid; omega

theorem exitW : WalkM (fixedIds ir inp) (· = (drvTargets ir inp).directDepthFault.toNat)
    (sDeopt ir inp) (sExit ir inp) := by
  have h1 := ((walk_midPhase (fixedIds ir inp) ir inp (sDeopt ir inp)).trans
    (walk_doorsPhase (fixedIds ir inp) ir inp (sMid ir inp).1 (by unfold proBound; omega) (doorBound_le_sMid ir inp))).trans
    (walk_sharedStubs _ ir inp (sDoors ir inp).1)
  have h2 : Walk (fixedIds ir inp)
      (((stubList (sDoors ir inp).1).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s)
        (sDoors ir inp).1).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
    unfold sShared sharedPhase; dsimp only; infer_instance
  exact ((h1.toM.trans (walkM_label _ _ _)).trans h2.toM).trans (walk_exitPhase _ ir inp _).toM

/-- The same, up to the shared code. -/
theorem restW : WalkM (fixedIds ir inp) (· = (drvTargets ir inp).directDepthFault.toNat)
    (sDeopt ir inp) (sFault ir inp) :=
  (exitW ir inp).trans (walk_faultPhase _ ir inp _).toM

/-- Every phase in front of the shared code. -/
theorem frontW : WalkM (fixedIds ir inp) (fun _ => True) (hotStart ir inp) (sFault ir inp) := by
  have h1 := (hotW ir inp 0 inp.headers.size).mono (N := fun _ => True) fun _ _ => trivial
  rw [Nat.zero_add] at h1
  exact (h1.trans (deoptW ir inp).toM).trans
    ((restW ir inp).mono fun _ _ => trivial)

/-! ## The ids of the prologues (`proBound`) -/

theorem hotStart_good_pro (hS : Small (hotStart ir inp)) :
    Good (proBound ir inp) (hotStart ir inp) := by
  have hg : Grew (CodeBuf.emptyWithCapacity 0 0 0) (hotStart ir inp).cb := by
    unfold hotStart; dsimp only; infer_instance
  have ho : (hotStart ir inp).targetOffs = Array.replicate (doorBound ir inp) 0 := rfl
  have noStub : ∀ (k : SharedStub) (v : UInt32), (hotStart ir inp).sharedStubs[k]? ≠ some v := fun k v hv => by
    change (({} : Std.HashMap SharedStub UInt32))[k]? = some v at hv
    rw [Std.HashMap.getElem?_empty] at hv
    cases hv
  refine ⟨rfl, (hotStart_ok ir inp).proBase, (hg.ext hS.2 (CodeBufFixupsWf.emptyWithCapacity 0 0 0)).2,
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

theorem walk_block_pro (i : Nat) (h : HotOk ir inp (hot ir inp i).1 (hot ir inp i).2) :
    Walk (proBound ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (hot ir inp (i + 1)).1 := by
  have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
  have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) := walk_labelSt ir inp i
  have hT : (est ir inp i).targets = drvTargets ir inp := w1.targets.trans h.targets
  have hsz : (hot ir inp i).1.targetOffs.size ≤ (labelSt ir inp i).targetOffs.size :=
    Nat.le_trans w1.size w2.size
  change Walk _ _ (hotNext ir inp i (hot ir inp i)).1
  unfold hotNext
  dsimp only
  rw [emitX64Block_split]
  have hbody : BodyAt (proBound ir inp)
      ((labelSt ir inp i).markTargetHere (inp.block i).startPc) (hot ir inp i).2 := by
    intro id hid hS _
    have hS' := small_mark hS
    exact (h.bodyPro id hid ((w1.trans w2).small hS')).mono (by rw [mark_size]; exact hsz)
  have hopen : Walk (proBound ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (blockOpen ir (hotPlan inp) (est ir inp i) (clearAt ir inp i) (inp.block i).startPc (proIdAt ir inp i)) := by
    unfold blockOpen
    dsimp only
    cases hc : clearAt ir inp i == 0 with
    | true => simp only [↓reduceIte, labelSt]; infer_instance
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hd : DynAt (proBound ir inp)
          ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
          (est ir inp i).allocTarget.2 := by
        refine ⟨fun hS _ => ?_⟩
        refine dynId_alloc_ge ir inp hT (Nat.le_trans h.proBase w1.size) ?_ hS
        rw [mark_size]
        unfold labelSt blockHead
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases proIdAt ir inp i <;> simp only [withCb_tasks, mark_size, alloc_size] <;> omega
      haveI := hd.all
      change Walk _ _ ((clearWindows (((labelSt ir inp i).markTargetHere _).withCb _) _).markTargetHere _)
      infer_instance
  exact walk_blockRest (h := hopen) ir _ _ _ _ _ _ _ _ _ hbody

theorem walkM_labelSt_pro (i : Nat) :
    WalkM (proBound ir inp) (fun t => ∃ pid, proIdAt ir inp i = some pid ∧ t = pid.toNat)
      (est ir inp i) (labelSt ir inp i) := by
  unfold labelSt blockHead
  dsimp only
  cases hp : proIdAt ir inp i with
  | none =>
    dsimp only
    exact (inferInstance : Walk (proBound ir inp) _ _).toM
  | some pid =>
    dsimp only
    cases clearAt ir inp i == 0 with
    | true =>
      simp only [↓reduceIte]
      exact ((walkM_label (B := proBound ir inp) (est ir inp i) pid).trans
        (inferInstance : Walk (proBound ir inp) _ _).toM).mono fun _ h => ⟨pid, rfl, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have w1 : Walk (proBound ir inp) (est ir inp i)
          ((est ir inp i).allocTarget.1.withCb fun b => emitJmpRelaxFixup b (est ir inp i).allocTarget.2) :=
        inferInstance
      exact ((w1.toM.trans (walkM_label (B := proBound ir inp) _ pid)).trans
        (inferInstance : Walk (proBound ir inp) _ _).toM).mono fun _ h => ⟨pid, rfl, h⟩

theorem walkM_block_pro (i : Nat) :
    WalkM (proBound ir inp)
      (fun t => t = (inp.block i).startPc.toNat ∨ ∃ pid, proIdAt ir inp i = some pid ∧ t = pid.toNat)
      (hot ir inp i).1 (hot ir inp (i + 1)).1 :=
  ((((walk_blockIn ir inp _ i _).toM.trans (walkM_labelSt_pro ir inp i)).mono fun _ h => Or.inr h).trans
    ((walkM_label (B := proBound ir inp) _ _).mono fun _ h => Or.inl h)).trans
    (walk_block_pro ir inp i (hot_ok ir inp i)).toM

theorem hotW_pro (i : Nat) : ∀ d, WalkM (proBound ir inp)
    (fun t => ∃ k, i ≤ k ∧ k < i + d ∧
      (t = (inp.block k).startPc.toNat ∨ ∃ pid, proIdAt ir inp k = some pid ∧ t = pid.toNat))
    (hot ir inp i).1 (hot ir inp (i + d)).1
  | 0 => (Walk.refl _ _).toM
  | d + 1 => ((hotW_pro i d).mono fun t ⟨k, h1, h2, h3⟩ => ⟨k, h1, by omega, h3⟩).trans
      ((walkM_block_pro ir inp (i + d)).mono fun t ht => ⟨i + d, by omega, by omega, ht⟩)

theorem restW_pro : WalkM (proBound ir inp) (· = (drvTargets ir inp).directDepthFault.toNat)
    (sDeopt ir inp) (sFault ir inp) := by
  have h1 := ((walk_midPhase (proBound ir inp) ir inp (sDeopt ir inp)).trans
    (walk_doorsPhase (proBound ir inp) ir inp (sMid ir inp).1 (Nat.le_refl _) (doorBound_le_sMid ir inp))).trans
    (walk_sharedStubs _ ir inp (sDoors ir inp).1)
  have h2 : Walk (proBound ir inp)
      (((stubList (sDoors ir inp).1).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s)
        (sDoors ir inp).1).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
    unfold sShared sharedPhase; dsimp only; infer_instance
  exact (((h1.toM.trans (walkM_label (B := proBound ir inp) _ _)).trans h2.toM).trans
    (walk_exitPhase (proBound ir inp) ir inp _).toM).trans
    (walk_faultPhase (proBound ir inp) ir inp _).toM


/-! ## The ids behind the doors (`doorBound`) -/

theorem hotStart_good_door (hS : Small (hotStart ir inp)) :
    Good (doorBound ir inp) (hotStart ir inp) := by
  have hg : Grew (CodeBuf.emptyWithCapacity 0 0 0) (hotStart ir inp).cb := by
    unfold hotStart; dsimp only; infer_instance
  have ho : (hotStart ir inp).targetOffs = Array.replicate (doorBound ir inp) 0 := rfl
  have noStub : ∀ (k : SharedStub) (v : UInt32), (hotStart ir inp).sharedStubs[k]? ≠ some v := fun k v hv => by
    change (({} : Std.HashMap SharedStub UInt32))[k]? = some v at hv
    rw [Std.HashMap.getElem?_empty] at hv
    cases hv
  refine ⟨rfl, (hotStart_ok ir inp).doorBase, (hg.ext hS.2 (CodeBufFixupsWf.emptyWithCapacity 0 0 0)).2,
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

theorem walk_block_door (i : Nat) (h : HotOk ir inp (hot ir inp i).1 (hot ir inp i).2) :
    Walk (doorBound ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (hot ir inp (i + 1)).1 := by
  have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
  have w2 : Walk (fixedIds ir inp) (est ir inp i) (labelSt ir inp i) := walk_labelSt ir inp i
  have hT : (est ir inp i).targets = drvTargets ir inp := w1.targets.trans h.targets
  have hsz : (hot ir inp i).1.targetOffs.size ≤ (labelSt ir inp i).targetOffs.size :=
    Nat.le_trans w1.size w2.size
  change Walk _ _ (hotNext ir inp i (hot ir inp i)).1
  unfold hotNext
  dsimp only
  rw [emitX64Block_split]
  have hbody : BodyAt (doorBound ir inp)
      ((labelSt ir inp i).markTargetHere (inp.block i).startPc) (hot ir inp i).2 := by
    intro id hid hS _
    have hS' := small_mark hS
    exact (h.bodyDoor id hid ((w1.trans w2).small hS')).mono (by rw [mark_size]; exact hsz)
  have hopen : Walk (doorBound ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
      (blockOpen ir (hotPlan inp) (est ir inp i) (clearAt ir inp i) (inp.block i).startPc (proIdAt ir inp i)) := by
    unfold blockOpen
    dsimp only
    cases hc : clearAt ir inp i == 0 with
    | true => simp only [↓reduceIte, labelSt]; infer_instance
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hd : DynAt (doorBound ir inp)
          ((labelSt ir inp i).markTargetHere (inp.block i).startPc)
          (est ir inp i).allocTarget.2 := by
        refine ⟨fun hS _ => ?_⟩
        refine dynId_alloc_ge ir inp hT (Nat.le_trans h.doorBase w1.size) ?_ hS
        rw [mark_size]
        unfold labelSt blockHead
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases proIdAt ir inp i <;> simp only [withCb_tasks, mark_size, alloc_size] <;> omega
      haveI := hd.all
      change Walk _ _ ((clearWindows (((labelSt ir inp i).markTargetHere _).withCb _) _).markTargetHere _)
      infer_instance
  exact walk_blockRest (h := hopen) ir _ _ _ _ _ _ _ _ _ hbody

theorem walkM_labelSt_door (i : Nat) :
    WalkM (doorBound ir inp) (fun t => ∃ pid, proIdAt ir inp i = some pid ∧ t = pid.toNat)
      (est ir inp i) (labelSt ir inp i) := by
  unfold labelSt blockHead
  dsimp only
  cases hp : proIdAt ir inp i with
  | none =>
    dsimp only
    exact (inferInstance : Walk (doorBound ir inp) _ _).toM
  | some pid =>
    dsimp only
    cases clearAt ir inp i == 0 with
    | true =>
      simp only [↓reduceIte]
      exact ((walkM_label (B := doorBound ir inp) (est ir inp i) pid).trans
        (inferInstance : Walk (doorBound ir inp) _ _).toM).mono fun _ h => ⟨pid, rfl, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have w1 : Walk (doorBound ir inp) (est ir inp i)
          ((est ir inp i).allocTarget.1.withCb fun b => emitJmpRelaxFixup b (est ir inp i).allocTarget.2) :=
        inferInstance
      exact ((w1.toM.trans (walkM_label (B := doorBound ir inp) _ pid)).trans
        (inferInstance : Walk (doorBound ir inp) _ _).toM).mono fun _ h => ⟨pid, rfl, h⟩

theorem walkM_block_door (i : Nat) :
    WalkM (doorBound ir inp)
      (fun t => t = (inp.block i).startPc.toNat ∨ ∃ pid, proIdAt ir inp i = some pid ∧ t = pid.toNat)
      (hot ir inp i).1 (hot ir inp (i + 1)).1 :=
  ((((walk_blockIn ir inp _ i _).toM.trans (walkM_labelSt_door ir inp i)).mono fun _ h => Or.inr h).trans
    ((walkM_label (B := doorBound ir inp) _ _).mono fun _ h => Or.inl h)).trans
    (walk_block_door ir inp i (hot_ok ir inp i)).toM

theorem hotW_door (i : Nat) : ∀ d, WalkM (doorBound ir inp)
    (fun t => ∃ k, i ≤ k ∧ k < i + d ∧
      (t = (inp.block k).startPc.toNat ∨ ∃ pid, proIdAt ir inp k = some pid ∧ t = pid.toNat))
    (hot ir inp i).1 (hot ir inp (i + d)).1
  | 0 => (Walk.refl _ _).toM
  | d + 1 => ((hotW_door i d).mono fun t ⟨k, h1, h2, h3⟩ => ⟨k, h1, by omega, h3⟩).trans
      ((walkM_block_door ir inp (i + d)).mono fun t ht => ⟨i + d, by omega, by omega, ht⟩)

end Chain

#trjitt_verify_axioms walk_block
#trjitt_verify_axioms hot_ok
#trjitt_verify_axioms hotW
#trjitt_verify_axioms hotStart_good
#trjitt_verify_axioms exitW
#trjitt_verify_axioms restW
#trjitt_verify_axioms frontW

end Trjitt.Backend.X64DriverTotal
