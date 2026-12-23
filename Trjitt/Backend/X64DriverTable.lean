import Trjitt.Backend.X64DriverWalkLayout
import Trjitt.Backend.ColdPoolDict

/-!
# The target table along the sequential driver

`Walk B s t` says the emitter state `t` was reached from `s` by emission that binds no target
id below `B`. The cursor grew (`Grew`), the target table did not shrink, the fixed ids are the
same, a well-formed table (`Good B`) stays well formed, and every entry below `B` is unchanged.
`B` is the number of ids the driver allocates up front: guest pcs, shared helpers and
out-of-compute descriptors. Everything an op, a slice or a loop superblock binds is an id it
allocated itself, so a whole hot block binds one id below `B`: its own start pc.

A target id is stored in 32 bits, so the law is stated for states below 4 Gi ids and 4 GiB of
code (`Small`), which every earlier state of the same emission inherits.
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
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-! ## Valid offsets under growth -/

/-- An instruction boundary of a cursor stays one in every buffer extending it. -/
theorem valid_of_ext {b cb : CodeBuf} (ext : X64Ext b cb) {off : Nat}
    (h : ValidX64TargetOff b off) : ValidX64TargetOff cb off :=
  ⟨Nat.le_trans h.1 ext.bytes.1, fun i hi => by
    by_cases hlt : i < b.fixups.size
    · have hp := ext.same i hlt
      rcases h.2 i hlt with h1 | h1
      · left; rw [hp.1]; exact h1
      · right; exact Nat.le_trans h1 hp.spanStart_le
    · right
      exact Nat.le_trans h.1 (ext.later i (by omega) hi)⟩

/-! ## The state invariant -/

/-- Below 4 Gi target ids and 4 GiB of code. -/
def Small (t : EmitState) : Prop := t.targetOffs.size < 2 ^ 32 ∧ t.cb.bytes.size < 2 ^ 32

/-- An id allocated during emission: at or above `B`, with a slot in the table. -/
def DynId (B : Nat) (t : EmitState) (tid : UInt32) : Prop :=
  B ≤ tid.toNat ∧ tid.toNat < t.targetOffs.size

/-- Every id a deferred task will bind was allocated during emission. -/
structure TaskIds (B : Nat) (t : EmitState) : Prop where
  deopt  : ∀ d ∈ t.coldDeopts, DynId B t d.targetId ∧ DynId B t d.rejoinTgt ∧
             ∀ e, d.external = some e → DynId B t e.1
  fault  : ∀ f ∈ t.faultStubs, DynId B t f.targetId
  exit   : ∀ e ∈ t.exitStubs, DynId B t e.targetId
  shared : ∀ (k : SharedStub) (v : UInt32), t.sharedStubs[k]? = some v → DynId B t v
  -- no two pending trap or exit stubs share an id, so each label is bound once
  faultNe : t.faultStubs.toList.Pairwise fun f g => f.targetId ≠ g.targetId
  exitNe  : t.exitStubs.toList.Pairwise fun e e' => e.targetId ≠ e'.targetId
  crossNe : ∀ e ∈ t.exitStubs, ∀ f ∈ t.faultStubs, e.targetId ≠ f.targetId
  -- a shared stub has an id of its own
  sharedNe : ∀ (k k' : SharedStub) (v : UInt32),
    t.sharedStubs[k]? = some v → t.sharedStubs[k']? = some v → k = k'
  sharedExit : ∀ (k : SharedStub) (v : UInt32), t.sharedStubs[k]? = some v → ∀ e ∈ t.exitStubs, v ≠ e.targetId
  sharedFault : ∀ (k : SharedStub) (v : UInt32), t.sharedStubs[k]? = some v → ∀ f ∈ t.faultStubs, v ≠ f.targetId

/-- Trap stubs, their descriptors, exit stubs and the cold pool are only ever appended, and a shared stub keeps its id. -/
structure TasksLe (s t : EmitState) : Prop where
  faults : s.faultStubs.toList <+: t.faultStubs.toList
  descs  : s.faultDescs.toList <+: t.faultDescs.toList
  exits  : s.exitStubs.toList <+: t.exitStubs.toList
  shared : ∀ (k : SharedStub) (v : UInt32), s.sharedStubs[k]? = some v → t.sharedStubs[k]? = some v
  pool   : ColdOp.PoolLe s.coldRawPool t.coldRawPool

theorem TasksLe.of_eq {s t : EmitState} (h1 : t.faultStubs = s.faultStubs)
    (h2 : t.faultDescs = s.faultDescs) (h3 : t.exitStubs = s.exitStubs)
    (h4 : t.sharedStubs = s.sharedStubs) (h5 : t.coldRawPool = s.coldRawPool := by rfl) : TasksLe s t :=
  ⟨by rw [h1]; exact List.prefix_refl _, by rw [h2]; exact List.prefix_refl _,
    by rw [h3]; exact List.prefix_refl _, fun k v h => by rw [h4]; exact h, by rw [h5]; exact .refl _⟩

theorem TasksLe.trans {s t u : EmitState} (h₁ : TasksLe s t) (h₂ : TasksLe t u) : TasksLe s u :=
  ⟨h₁.faults.trans h₂.faults, h₁.descs.trans h₂.descs, h₁.exits.trans h₂.exits,
    fun k v h => h₂.shared k v (h₁.shared k v h), h₁.pool.trans h₂.pool⟩

/-- The table indexes ids directly, holds the `B` fixed ids, and every entry is an instruction
    boundary of the well-formed cursor (an unbound entry holds offset 0). -/
structure Good (B : Nat) (t : EmitState) : Prop where
  skip  : t.targets.skip = 0
  base  : B ≤ t.targetOffs.size
  wf    : CodeBufFixupsWf t.cb
  valid : ∀ i, i < t.targetOffs.size → ValidX64TargetOff t.cb t.targetOffs[i]!.toNat
  ids   : TaskIds B t

/-- `t` was reached from `s` by emission that binds no id below `B`. -/
class Walk (B : Nat) (s t : EmitState) : Prop where
  cb      : Grew s.cb t.cb
  size    : s.targetOffs.size ≤ t.targetOffs.size
  targets : t.targets = s.targets
  good    : Small t → Good B s → Good B t
  keep    : Small t → Good B s → ∀ i, i < B → t.targetOffs[i]! = s.targetOffs[i]!
  tasks   : TasksLe s t

theorem Walk.small {B : Nat} {s t : EmitState} (h : Walk B s t) (ht : Small t) : Small s :=
  ⟨Nat.lt_of_le_of_lt h.size ht.1, Nat.lt_of_le_of_lt h.cb.le ht.2⟩

instance Walk.refl (B : Nat) (s : EmitState) : Walk B s s :=
  ⟨inferInstance, Nat.le_refl _, rfl, fun _ h => h, fun _ _ _ _ => rfl, .of_eq rfl rfl rfl rfl⟩

theorem Walk.trans {B : Nat} {s t u : EmitState} (h₁ : Walk B s t) (h₂ : Walk B t u) :
    Walk B s u where
  cb := h₁.cb.trans h₂.cb
  size := Nat.le_trans h₁.size h₂.size
  targets := h₂.targets.trans h₁.targets
  good := fun hu hs => h₂.good hu (h₁.good (h₂.small hu) hs)
  keep := fun hu hs i hi =>
    (h₂.keep hu (h₁.good (h₂.small hu) hs) i hi).trans (h₁.keep (h₂.small hu) hs i hi)
  tasks := h₁.tasks.trans h₂.tasks

/-- `t` is no smaller than `s`, in target ids and in bytes. Unlike `Walk` this holds from a
    state in the middle of an emitter, so it carries an id from its allocation to its use. -/
class Len (s t : EmitState) : Prop where
  size  : s.targetOffs.size ≤ t.targetOffs.size
  bytes : s.cb.bytes.size ≤ t.cb.bytes.size

theorem Len.small {s t : EmitState} (h : Len s t) (ht : Small t) : Small s :=
  ⟨Nat.lt_of_le_of_lt h.size ht.1, Nat.lt_of_le_of_lt h.bytes ht.2⟩

instance Len.refl (s : EmitState) : Len s s := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Len.trans {s t u : EmitState} (h₁ : Len s t) (h₂ : Len t u) : Len s u :=
  ⟨Nat.le_trans h₁.size h₂.size, Nat.le_trans h₁.bytes h₂.bytes⟩

theorem Walk.len {B : Nat} {s t : EmitState} (h : Walk B s t) : Len s t := ⟨h.size, h.cb.le⟩

/-- Extend a length bound over one walked emitter. -/
theorem Len.walk {B : Nat} {s t u : EmitState} (h : Len s t) (w : Walk B t u) : Len s u :=
  h.trans w.len

theorem DynId.mono {B : Nat} {s t : EmitState} {tid : UInt32}
    (hs : s.targetOffs.size ≤ t.targetOffs.size) (h : DynId B s tid) : DynId B t tid :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 hs⟩

theorem TaskIds.mono {B : Nat} {s t : EmitState} (hs : s.targetOffs.size ≤ t.targetOffs.size)
    (h1 : t.coldDeopts = s.coldDeopts) (h2 : t.faultStubs = s.faultStubs)
    (h3 : t.exitStubs = s.exitStubs) (h4 : t.sharedStubs = s.sharedStubs)
    (h : TaskIds B s) : TaskIds B t where
  deopt := fun d hd => by
    rw [h1] at hd
    obtain ⟨a, b, c⟩ := h.deopt d hd
    exact ⟨a.mono hs, b.mono hs, fun e he => (c e he).mono hs⟩
  fault := fun f hf => by rw [h2] at hf; exact (h.fault f hf).mono hs
  exit := fun e he => by rw [h3] at he; exact (h.exit e he).mono hs
  shared := fun k v hv => by rw [h4] at hv; exact (h.shared k v hv).mono hs
  faultNe := by rw [h2]; exact h.faultNe
  exitNe := by rw [h3]; exact h.exitNe
  crossNe := by rw [h2, h3]; exact h.crossNe
  sharedNe := by rw [h4]; exact h.sharedNe
  sharedExit := by rw [h3, h4]; exact h.sharedExit
  sharedFault := by rw [h2, h4]; exact h.sharedFault

/-! ## Single state operations -/

/-- Code appended at the cursor, with the tasks untouched. -/
theorem Walk.of_cb {B : Nat} {s t : EmitState} (hg : Grew s.cb t.cb)
    (ht : t.toEmitTasks = s.toEmitTasks) : Walk B s t where
  cb := hg
  size := by rw [ht]; exact Nat.le_refl _
  targets := by rw [ht]
  good := fun hS hs => by
    obtain ⟨e, w⟩ := hg.ext hS.2 hs.wf
    exact ⟨by rw [ht]; exact hs.skip, by rw [ht]; exact hs.base, w,
      fun i hi => by rw [ht] at hi ⊢; exact valid_of_ext e (hs.valid i hi),
      hs.ids.mono (by rw [ht]; exact Nat.le_refl _) (by rw [ht]) (by rw [ht]) (by rw [ht])
        (by rw [ht])⟩
  keep := fun _ _ i _ => by rw [ht]
  tasks := .of_eq (by rw [ht]) (by rw [ht]) (by rw [ht]) (by rw [ht]) (by rw [ht])

instance walk_withCb {B : Nat} {s : EmitState} (st : EmitState) (f : CodeBuf → CodeBuf)
    [h : Walk B s st] [hf : ∀ b, Grew b (f b)] : Walk B s (st.withCb f) :=
  h.trans (Walk.of_cb (by rw [withCb_cb]; exact hf _) (withCb_tasks st f))

theorem set!_get!_ne {xs : Array UInt32} {i j : Nat} (v : UInt32) (h : i ≠ j) :
    (xs.set! i v)[j]! = xs[j]! := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds_ne h]

theorem set!_get!_eq {xs : Array UInt32} {i : Nat} (v : UInt32) (h : i < xs.size) :
    (xs.set! i v)[i]! = v := by
  rw [getElem!_pos _ i (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h)]
  simp [Array.set!_eq_setIfInBounds]

theorem setTargetOff_offs (st : EmitState) (tid : UInt32) (off : Nat)
    (hs : st.targets.skip = 0) :
    (st.setTargetOff tid off).targetOffs = st.targetOffs.set! tid.toNat off.toUInt32 := by
  have hx : targetIndex st.targets tid.toNat = tid.toNat := by simp [targetIndex, hs]
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.setTargetOff]
  rw [hx]
  split
  · rfl
  · rename_i h
    simp only [Array.set!_eq_setIfInBounds]
    exact (Array.setIfInBounds_eq_of_size_le (by omega)).symm

theorem mark_offs (st : EmitState) (tid : UInt32) (hs : st.targets.skip = 0) :
    (st.markTargetHere tid).targetOffs =
      st.targetOffs.set! tid.toNat st.cb.bytes.size.toUInt32 :=
  setTargetOff_offs st tid _ hs

theorem mark_size (st : EmitState) (tid : UInt32) :
    (st.markTargetHere tid).targetOffs.size = st.targetOffs.size := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.markTargetHere, EmitState.setTargetOff]
  split <;> simp [Array.set!_eq_setIfInBounds]

theorem mark_tasks (st : EmitState) (tid : UInt32) :
    (st.markTargetHere tid).coldDeopts = st.coldDeopts ∧
    (st.markTargetHere tid).faultStubs = st.faultStubs ∧
    (st.markTargetHere tid).exitStubs = st.exitStubs ∧
    (st.markTargetHere tid).sharedStubs = st.sharedStubs ∧
    (st.markTargetHere tid).faultDescs = st.faultDescs ∧
    (st.markTargetHere tid).coldRawPool = st.coldRawPool := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.markTargetHere, EmitState.setTargetOff]
  split <;> simp

/-- Binding any id to the cursor keeps the table well formed. -/
theorem Good.mark {B : Nat} {st : EmitState} (h : Good B st) (hS : st.cb.bytes.size < 2 ^ 32)
    (tid : UInt32) : Good B (st.markTargetHere tid) := by
  obtain ⟨t1, t2, t3, t4, _, _⟩ := mark_tasks st tid
  refine ⟨by rw [markTargetHere_targets]; exact h.skip, by rw [mark_size]; exact h.base,
    by rw [markTargetHere_cb]; exact h.wf, fun i hi => ?_,
    h.ids.mono (by rw [mark_size]; exact Nat.le_refl _) t1 t2 t3 t4⟩
  rw [mark_size] at hi
  rw [markTargetHere_cb, mark_offs _ _ h.skip]
  by_cases hti : tid.toNat = i
  · subst hti
    rw [set!_get!_eq _ hi, toUInt32_toNat_of_lt hS]
    exact valid_of_cursor h.wf (X64Ext.refl _)
  · rw [set!_get!_ne _ hti]
    exact h.valid i hi

instance len_withCb {s : EmitState} (st : EmitState) (f : CodeBuf → CodeBuf) [h : Len s st]
    [hf : ∀ b, Grew b (f b)] : Len s (st.withCb f) :=
  h.walk (B := 0) (walk_withCb st f)

instance len_mark {s : EmitState} (st : EmitState) (tid : UInt32) [h : Len s st] :
    Len s (st.markTargetHere tid) :=
  h.trans ⟨by rw [mark_size]; exact Nat.le_refl _, by rw [markTargetHere_cb]; exact Nat.le_refl _⟩

instance len_ite {s : EmitState} {c : Prop} [Decidable c] {x y : EmitState}
    [h1 : Len s x] [h2 : Len s y] : Len s (if c then x else y) := by
  split <;> assumption

/-- An id bound during emission, as an instance the walk can find: `B ≤ tid` in every state
    `t` reached from `s`. -/
class Dyn (B : Nat) (s t : EmitState) (tid : UInt32) : Prop where
  dyn : Small t → Good B s → DynId B t tid

/-- An id parameter known to be dynamic in the state the emitter starts from. -/
structure DynAt (B : Nat) (s : EmitState) (tid : UInt32) : Prop where
  dyn : Small s → Good B s → DynId B s tid

/-- It stays dynamic in every state reached from there. As a local instance this lets the walk find it. -/
theorem DynAt.all {B : Nat} {s : EmitState} {tid : UInt32} (h : DynAt B s tid) (t : EmitState)
    [w : Walk B s t] : Dyn B s t tid :=
  ⟨fun hS hg => (h.dyn (w.small hS) hg).mono w.size⟩

instance walk_mark {B : Nat} {s : EmitState} (st : EmitState) (tid : UInt32) [h : Walk B s st]
    [d : Dyn B s st tid] : Walk B s (st.markTargetHere tid) where
  cb := by have := h.cb; infer_instance
  size := by rw [mark_size]; exact h.size
  targets := (markTargetHere_targets _ _).trans h.targets
  good := fun hS hs => by
    have hS' : Small st := by unfold Small at hS ⊢; rwa [mark_size, markTargetHere_cb] at hS
    exact (h.good hS' hs).mark hS'.2 tid
  keep := fun hS hs i hi => by
    have hS' : Small st := by unfold Small at hS ⊢; rwa [mark_size, markTargetHere_cb] at hS
    have hd := (d.dyn hS' hs).1
    rw [mark_offs _ _ (h.good hS' hs).skip, set!_get!_ne _ (by omega)]
    exact h.keep hS' hs i hi
  tasks := by
    obtain ⟨_, t2, t3, t4, t5, t6⟩ := mark_tasks st tid
    exact h.tasks.trans (.of_eq t2 t5 t3 t4 t6)

/-! ## Allocation -/

theorem alloc_id {n : Nat} (h : n + 1 < 2 ^ 32) : (n + 0).toUInt32.toNat = n := by
  rw [Nat.add_zero]; exact toUInt32_toNat_of_lt (by omega)

theorem push_get!_of_lt {xs : Array UInt32} {v : UInt32} {i : Nat} (h : i < xs.size) :
    (xs.push v)[i]! = xs[i]! := push_get!_lt xs v h

/-- One fresh, unbound id, and possibly one more task that names it. -/
theorem walk_alloc {st t : EmitState} {B : Nat} (hcb : t.cb = st.cb)
    (hoffs : t.targetOffs = st.targetOffs.push 0) (htg : t.targets = st.targets)
    (hids : t.targetOffs.size < 2 ^ 32 → Good B st → TaskIds B t) (htk : TasksLe st t) : Walk B st t where
  cb := by rw [hcb]; infer_instance
  size := by rw [hoffs, Array.size_push]; omega
  targets := htg
  good := fun hS hs => by
    refine ⟨by rw [htg]; exact hs.skip, by rw [hoffs, Array.size_push]; have := hs.base; omega,
      by rw [hcb]; exact hs.wf, fun i hi => ?_, hids hS.1 hs⟩
    rw [hoffs, Array.size_push] at hi
    rw [hcb, hoffs]
    by_cases hlt : i < st.targetOffs.size
    · rw [push_get!_of_lt hlt]; exact hs.valid i hlt
    · have : i = st.targetOffs.size := by omega
      subst this
      rw [push_get!_eq]
      exact valid_zero _
  keep := fun _ hs i hi => by
    rw [hoffs, push_get!_of_lt (by have := hs.base; omega)]
  tasks := htk

/-- An id already in the table is not the one an allocation returns. -/
theorem dynId_ne_new {B : Nat} {st : EmitState} {id : UInt32} (hs : Good B st)
    (hS : st.targetOffs.size + 1 < 2 ^ 32) (h : DynId B st id) :
    id ≠ (st.targetOffs.size + st.targets.skip).toUInt32 := by
  intro e
  have h2 := h.2
  rw [e, hs.skip, alloc_id hS] at h2
  omega

/-- The id returned by an allocation in `st`. -/
theorem dynId_new {B : Nat} {st t : EmitState} (hs : Good B st)
    (hoffs : t.targetOffs = st.targetOffs.push 0) (hS : t.targetOffs.size < 2 ^ 32) :
    DynId B t (st.targetOffs.size + st.targets.skip).toUInt32 := by
  rw [hoffs, Array.size_push] at hS
  have hb := hs.base
  refine ⟨?_, ?_⟩
  · rw [hs.skip, alloc_id hS]; exact hb
  · rw [hs.skip, alloc_id hS, hoffs, Array.size_push]; omega

theorem allocTarget_facts (st : EmitState) :
    st.allocTarget.1.targetOffs = st.targetOffs.push 0 ∧
    st.allocTarget.1.targets = st.targets ∧
    st.allocTarget.2 = (st.targetOffs.size + st.targets.skip).toUInt32 ∧
    st.allocTarget.1.coldDeopts = st.coldDeopts ∧ st.allocTarget.1.faultStubs = st.faultStubs ∧
    st.allocTarget.1.exitStubs = st.exitStubs ∧
    st.allocTarget.1.sharedStubs = st.sharedStubs ∧ st.allocTarget.1.faultDescs = st.faultDescs := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem walk_allocTarget_self (B : Nat) (st : EmitState) : Walk B st st.allocTarget.1 := by
  obtain ⟨h1, h2, _, h4, h5, h6, h7, h8⟩ := allocTarget_facts st
  exact walk_alloc (allocTarget_cb st) h1 h2 (fun _ hs =>
    hs.ids.mono (by rw [h1, Array.size_push]; omega) h4 h5 h6 h7) (.of_eq h5 h8 h6 h7)

instance walk_allocTarget {B : Nat} {s : EmitState} (st : EmitState) [h : Walk B s st] :
    Walk B s st.allocTarget.1 := h.trans (walk_allocTarget_self B st)

instance len_allocTarget {s : EmitState} (st : EmitState) [h : Len s st] :
    Len s st.allocTarget.1 := h.walk (walk_allocTarget_self 0 st)

/-- The id an allocation returned is dynamic in every state reached after it. -/
instance dyn_allocTarget {B : Nat} {s t : EmitState} (st : EmitState) [h : Walk B s st]
    [w : Len st.allocTarget.1 t] : Dyn B s t st.allocTarget.2 where
  dyn := fun hS hg => by
    obtain ⟨h1, h2, h3, _⟩ := allocTarget_facts st
    have hA := w.small hS
    rw [h3]
    exact (dynId_new (h.good ((walk_allocTarget_self B st).small hA) hg) h1 hA.1).mono w.size

theorem walk_allocFaultStub_self (B : Nat) (st : EmitState) (pc : UInt32) (r : Nat)
    (e : ExitCode) (l k : UInt8) : Walk B st (st.allocFaultStub pc r e l k).1 := by
  refine walk_alloc (allocFaultStub_cb st pc r e l k) ?_ ?_ (fun hS hs => ?_) ?_
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  · have hoffs : (st.allocFaultStub pc r e l k).1.targetOffs = st.targetOffs.push 0 := by
      rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
    have hnew := dynId_new hs hoffs hS
    have hle : st.targetOffs.size ≤ (st.allocFaultStub pc r e l k).1.targetOffs.size := by
      rw [hoffs, Array.size_push]; omega
    have hi := hs.ids
    have hfresh := fun id h => dynId_ne_new (id := id) hs (by rwa [hoffs, Array.size_push] at hS) h
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    refine ⟨fun d hd => ?_, fun f hf => ?_, fun x hx => (hi.exit x hx).mono hle,
      fun key v hv => (hi.shared key v hv).mono hle, ?_, hi.exitNe, fun x hx f hf => ?_, hi.sharedNe,
      hi.sharedExit, fun key v hv f hf => ?_⟩
    · obtain ⟨a, b, c⟩ := hi.deopt d hd
      exact ⟨a.mono hle, b.mono hle, fun x hx => (c x hx).mono hle⟩
    · rcases Array.mem_push.mp hf with hf | hf
      · exact (hi.fault f hf).mono hle
      · subst hf; exact hnew
    · refine (Array.toList_push ▸ List.pairwise_append.mpr ⟨hi.faultNe, List.pairwise_singleton _ _, ?_⟩)
      intro f hf g hg
      rw [List.mem_singleton.mp hg]
      exact hfresh _ (hi.fault f (Array.mem_toList_iff.mp hf))
    · rcases Array.mem_push.mp hf with hf | hf
      · exact hi.crossNe x hx f hf
      · subst hf; exact hfresh _ (hi.exit x hx)
    · rcases Array.mem_push.mp hf with hf | hf
      · exact hi.sharedFault key v hv f hf
      · subst hf; exact hfresh _ (hi.shared key v hv)
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨Array.toList_push ▸ List.prefix_append _ _, Array.toList_push ▸ List.prefix_append _ _,
      List.prefix_refl _, fun _ _ h => h, .refl _⟩

instance walk_allocFaultStub {B : Nat} {s : EmitState} (st : EmitState) (pc : UInt32) (r : Nat)
    (e : ExitCode) (l k : UInt8) [h : Walk B s st] : Walk B s (st.allocFaultStub pc r e l k).1 :=
  h.trans (walk_allocFaultStub_self B st pc r e l k)

instance len_allocFaultStub {s : EmitState} (st : EmitState) (pc : UInt32) (r : Nat)
    (e : ExitCode) (l k : UInt8) [h : Len s st] : Len s (st.allocFaultStub pc r e l k).1 :=
  h.walk (walk_allocFaultStub_self 0 st pc r e l k)

theorem walk_allocExitStub_self (B : Nat) (st : EmitState) (pc : UInt32) (r : Nat) :
    Walk B st (st.allocExitStub pc r).1 := by
  refine walk_alloc (allocExitStub_cb st pc r) ?_ ?_ (fun hS hs => ?_) ?_
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  · have hoffs : (st.allocExitStub pc r).1.targetOffs = st.targetOffs.push 0 := by
      rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
    have hnew := dynId_new hs hoffs hS
    have hle : st.targetOffs.size ≤ (st.allocExitStub pc r).1.targetOffs.size := by
      rw [hoffs, Array.size_push]; omega
    have hi := hs.ids
    have hfresh := fun id h => dynId_ne_new (id := id) hs (by rwa [hoffs, Array.size_push] at hS) h
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    refine ⟨fun d hd => ?_, fun f hf => (hi.fault f hf).mono hle, fun x hx => ?_,
      fun key v hv => (hi.shared key v hv).mono hle, hi.faultNe, ?_, fun x hx f hf => ?_, hi.sharedNe,
      fun key v hv x hx => ?_, hi.sharedFault⟩
    · obtain ⟨a, b, c⟩ := hi.deopt d hd
      exact ⟨a.mono hle, b.mono hle, fun x hx => (c x hx).mono hle⟩
    · rcases Array.mem_push.mp hx with hx | hx
      · exact (hi.exit x hx).mono hle
      · subst hx; exact hnew
    · refine (Array.toList_push ▸ List.pairwise_append.mpr ⟨hi.exitNe, List.pairwise_singleton _ _, ?_⟩)
      intro f hf g hg
      rw [List.mem_singleton.mp hg]
      exact hfresh _ (hi.exit f (Array.mem_toList_iff.mp hf))
    · rcases Array.mem_push.mp hx with hx | hx
      · exact hi.crossNe x hx f hf
      · subst hx; exact (hfresh _ (hi.fault f hf)).symm
    · rcases Array.mem_push.mp hx with hx | hx
      · exact hi.sharedExit key v hv x hx
      · subst hx; exact hfresh _ (hi.shared key v hv)
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨List.prefix_refl _, List.prefix_refl _, Array.toList_push ▸ List.prefix_append _ _,
      fun _ _ h => h, .refl _⟩

instance walk_allocExitStub {B : Nat} {s : EmitState} (st : EmitState) (pc : UInt32) (r : Nat)
    [h : Walk B s st] : Walk B s (st.allocExitStub pc r).1 :=
  h.trans (walk_allocExitStub_self B st pc r)

instance len_allocExitStub {s : EmitState} (st : EmitState) (pc : UInt32) (r : Nat)
    [h : Len s st] : Len s (st.allocExitStub pc r).1 := h.walk (walk_allocExitStub_self 0 st pc r)

deriving instance ReflBEq, LawfulBEq for SharedStub

theorem mem_stubList {st : EmitState} {kt : SharedStub × UInt32} : kt ∈ stubList st ↔ st.sharedStubs[kt.1]? = some kt.2 := by
  rw [stubList, (List.mergeSort_perm _ _).mem_iff]
  exact Std.HashMap.mem_toList_iff_getElem?_eq_some

theorem stubList_distinct (st : EmitState) : (stubList st).Pairwise fun a b => (a.1 == b.1) = false :=
  (List.mergeSort_perm _ _).symm.pairwise (Std.HashMap.distinct_keys_toList (m := st.sharedStubs))
    fun h => by rw [BEq.comm]; exact h

theorem stubList_length (st : EmitState) : (stubList st).length = st.sharedStubs.size := by
  rw [stubList, List.length_mergeSort, Std.HashMap.length_toList]

theorem walk_stubFor_self (B : Nat) (st : EmitState) (key : SharedStub) :
    Walk B st (st.stubFor key).1 := by
  unfold EmitState.stubFor
  split
  · infer_instance
  · refine walk_alloc ?_ ?_ ?_ (fun hS hs => ?_) ?_
    · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
    · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
    · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
    · have hle : st.targetOffs.size ≤ (st.targetOffs.push 0).size := by
        rw [Array.size_push]; omega
      have hi := hs.ids
      have ins : ∀ (m : Std.HashMap SharedStub UInt32) (x : UInt32) (k : SharedStub),
          (m.insert key x)[k]? = if key == k then some x else m[k]? :=
        fun m x k => Std.HashMap.getElem?_insert
      have hnew := fun t h1 h2 => dynId_new (t := t) hs h1 h2
      have hfresh := fun (h : (st.targetOffs.push 0).size < 2 ^ 32) id hid =>
        dynId_ne_new (id := id) hs (by rwa [Array.size_push] at h) hid
      rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
      refine ⟨fun d hd => ?_, fun f hf => (hi.fault f hf).mono hle,
        fun x hx => (hi.exit x hx).mono hle, fun k v hv => ?_, hi.faultNe, hi.exitNe, hi.crossNe,
        fun k k' v hv hv' => ?_, fun k v hv x hx => ?_, fun k v hv f hf => ?_⟩
      · obtain ⟨a, b, c⟩ := hi.deopt d hd
        exact ⟨a.mono hle, b.mono hle, fun x hx => (c x hx).mono hle⟩
      · rw [ins] at hv
        split at hv
        · cases hv; exact hnew _ rfl hS
        · exact (hi.shared k v hv).mono hle
      · rw [ins] at hv hv'
        split at hv <;> split at hv' <;> rename_i h1 h2
        · exact (eq_of_beq h1).symm.trans (eq_of_beq h2)
        · cases hv; exact absurd rfl (hfresh hS _ (hi.shared k' _ hv'))
        · cases hv'; exact absurd rfl (hfresh hS _ (hi.shared k _ hv))
        · exact hi.sharedNe k k' v hv hv'
      · rw [ins] at hv
        split at hv
        · cases hv; exact (hfresh hS _ (hi.exit x hx)).symm
        · exact hi.sharedExit k v hv x hx
      · rw [ins] at hv
        split at hv
        · cases hv; exact (hfresh hS _ (hi.fault f hf)).symm
        · exact hi.sharedFault k v hv f hf
    · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
      refine ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, fun k v hv => ?_, .refl _⟩
      show (Std.HashMap.insert _ key _)[k]? = some v
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i hnone h1
        rw [eq_of_beq h1] at hnone
        exact absurd (hnone.symm.trans hv) (by simp)
      · exact hv

instance walk_stubFor {B : Nat} {s : EmitState} (st : EmitState) (key : SharedStub)
    [h : Walk B s st] : Walk B s (st.stubFor key).1 := h.trans (walk_stubFor_self B st key)

instance len_stubFor {s : EmitState} (st : EmitState) (key : SharedStub) [h : Len s st] :
    Len s (st.stubFor key).1 := h.walk (walk_stubFor_self 0 st key)

theorem walk_offerColdRun_self (B : Nat) (st : EmitState) (ir : PackedIrProg)
    (sp ep cost : Nat) : Walk B st (st.offerColdRun ir sp ep cost).1 where
  cb := by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact .refl _
  size := by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact Nat.le_refl _
  targets := by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  good := fun _ hs => by
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨hs.skip, hs.base, hs.wf, hs.valid,
      ⟨hs.ids.1, hs.ids.2, hs.ids.3, hs.ids.4, hs.ids.5, hs.ids.6, hs.ids.7, hs.ids.8, hs.ids.9, hs.ids.10⟩⟩
  keep := fun _ _ _ _ => by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  tasks := by
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, fun _ _ h => h, ColdOp.poolLe_appendRun _ ir sp ep cost⟩

theorem walk_appendColdRun_self (B : Nat) (st : EmitState) (ir : PackedIrProg)
    (sp ep cost : Nat) : Walk B st (st.appendColdRun ir sp ep cost).1 := by
  unfold EmitState.appendColdRun
  split
  · exact walk_offerColdRun_self B st ir sp ep cost
  · exact .refl _ _

instance walk_appendColdRun {B : Nat} {s : EmitState} (st : EmitState) (ir : PackedIrProg)
    (sp ep cost : Nat) [h : Walk B s st] : Walk B s (st.appendColdRun ir sp ep cost).1 :=
  h.trans (walk_appendColdRun_self B st ir sp ep cost)

/-- The external continuation of a task names a dynamic id. -/
class DynExt (B : Nat) (s t : EmitState) (e : Option (UInt32 × UInt32 × UInt32)) : Prop where
  dyn : Small t → Good B s → ∀ x, e = some x → DynId B t x.1

instance dynExt_none {B : Nat} {s t : EmitState} : DynExt B s t none := ⟨by intros; contradiction⟩

instance walk_pushColdDeopt {B : Nat} {s : EmitState} (st : EmitState) (t : ColdDeoptTask)
    [h : Walk B s st] [d1 : Dyn B s st t.targetId] [d2 : Dyn B s st t.rejoinTgt]
    [d3 : DynExt B s st t.external] : Walk B s (st.pushColdDeopt t) where
  cb := by have := h.cb; infer_instance
  size := by
    have := h.size
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact this
  targets := by
    have := h.targets
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact this
  good := fun hS hs => by
    have hS' : Small st := by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact hS
    have g := h.good hS' hs
    have a1 := d1.dyn hS' hs
    have a2 := d2.dyn hS' hs
    have a3 := d3.dyn hS' hs
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    refine ⟨g.skip, g.base, g.wf, g.valid, ⟨fun d hd => ?_, g.ids.2, g.ids.3, g.ids.4,
      g.ids.5, g.ids.6, g.ids.7, g.ids.8, g.ids.9, g.ids.10⟩⟩
    rcases Array.mem_push.mp hd with hd | hd
    · exact g.ids.1 d hd
    · subst hd; exact ⟨a1, a2, a3⟩
  keep := fun hS hs => by
    have hS' : Small st := by rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact hS
    have := h.keep hS' hs
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact this
  tasks := h.tasks.trans (by
    rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact .of_eq rfl rfl rfl rfl)

instance walk_ite {B : Nat} {s : EmitState} {c : Prop} [Decidable c] {x y : EmitState}
    [h1 : Walk B s x] [h2 : Walk B s y] : Walk B s (if c then x else y) := by
  split <;> assumption

instance walk_fst_ite {B : Nat} {s : EmitState} {α : Type} {c : Prop} [Decidable c]
    {p q : EmitState × α} [h1 : Walk B s p.1] [h2 : Walk B s q.1] :
    Walk B s (if c then p else q).1 := by
  split <;> assumption

/-! ## Loops inside an emitter -/

/-- One loop iteration, as an instance the walk can find. -/
class WalkStep (B : Nat) (s : EmitState) (m : Id (ForInStep EmitState)) : Prop where
  walk : Walk B s (stepVal m.run)

instance walkStep_yield {B : Nat} {s : EmitState} (t : EmitState) [h : Walk B s t] :
    WalkStep B s (pure (ForInStep.yield t)) := ⟨h⟩

theorem walk_forIn_range_from {B : Nat} {s : EmitState} (r : Std.Legacy.Range)
    (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState)) (h : Walk B s init)
    (hf : ∀ k t, WalkStep B t (f k t)) : Walk B s (forIn r init f : Id EmitState).run :=
  forIn_range_inv (fun t => Walk B s t) r init f h fun k t ht => ht.trans (hf k t).walk

instance walk_forIn_range {B : Nat} {s : EmitState} (r : Std.Legacy.Range) (init : EmitState)
    (f : Nat → EmitState → Id (ForInStep EmitState)) [h : Walk B s init]
    [hf : ∀ k t, WalkStep B t (f k t)] : Walk B s (forIn r init f : Id EmitState).run :=
  walk_forIn_range_from r init f h hf

instance len_forIn_range {s : EmitState} (r : Std.Legacy.Range) (init : EmitState)
    (f : Nat → EmitState → Id (ForInStep EmitState)) [h : Len s init]
    [hf : ∀ k t, WalkStep 0 t (f k t)] : Len s (forIn r init f : Id EmitState).run :=
  h.walk (walk_forIn_range_from r init f (Walk.refl 0 init) hf)

#trjitt_verify_axioms valid_of_ext
#trjitt_verify_axioms Walk.trans
#trjitt_verify_axioms Good.mark
#trjitt_verify_axioms walk_mark
#trjitt_verify_axioms walk_allocTarget
#trjitt_verify_axioms walk_allocFaultStub
#trjitt_verify_axioms walk_allocExitStub
#trjitt_verify_axioms walk_stubFor
#trjitt_verify_axioms walk_pushColdDeopt

end Trjitt.Backend.X64DriverTotal
