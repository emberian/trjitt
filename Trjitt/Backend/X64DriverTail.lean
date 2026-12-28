import Trjitt.Backend.X64DriverTableCold

/-!
# The target table behind the stubs

`Reach M s t`: `t` was reached from `s` by emission that rebinds only the existing ids in `M`.
It is the law of the shared runtime code and the data behind the stubs, where every label is
either a fixed id of a helper or an id the cold stepper allocated for itself; it also closes
the laws of the earlier phases into one chain.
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## Tables over buffers -/

/-- A target table over a buffer: the buffer is well formed and every entry is an instruction
    boundary of it. -/
structure TabOk (b : CodeBuf) (o : Array UInt32) : Prop where
  wf    : CodeBufFixupsWf b
  valid : ∀ i, i < o.size → ValidX64TargetOff b o[i]!.toNat

/-- `(b, o)` was reached from `(b₀, o₀)` by emission that rebinds only the ids in `M` among
    those of `o₀`. -/
structure ReachB (M : Nat → Prop) (b₀ : CodeBuf) (o₀ : Array UInt32) (b : CodeBuf)
    (o : Array UInt32) : Prop where
  cb   : Grew b₀ b
  size : o₀.size ≤ o.size
  ok   : b.bytes.size < 2 ^ 32 → TabOk b₀ o₀ → TabOk b o
  keep : ∀ i, i < o₀.size → ¬ M i → o[i]! = o₀[i]!

theorem ReachB.refl (M : Nat → Prop) (b : CodeBuf) (o : Array UInt32) : ReachB M b o b o :=
  ⟨inferInstance, Nat.le_refl _, fun _ h => h, fun _ _ _ => rfl⟩

theorem ReachB.trans {M : Nat → Prop} {b₀ b₁ b₂ : CodeBuf} {o₀ o₁ o₂ : Array UInt32}
    (h₁ : ReachB M b₀ o₀ b₁ o₁) (h₂ : ReachB M b₁ o₁ b₂ o₂) : ReachB M b₀ o₀ b₂ o₂ where
  cb := h₁.cb.trans h₂.cb
  size := Nat.le_trans h₁.size h₂.size
  ok := fun hb h => h₂.ok hb (h₁.ok (Nat.lt_of_le_of_lt h₂.cb.le hb) h)
  keep := fun i hi hm =>
    (h₂.keep i (Nat.lt_of_lt_of_le hi h₁.size) hm).trans (h₁.keep i hi hm)

theorem ReachB.mono {M N : Nat → Prop} {b₀ b : CodeBuf} {o₀ o : Array UInt32}
    (h : ReachB M b₀ o₀ b o) (hmn : ∀ i, M i → N i) : ReachB N b₀ o₀ b o :=
  ⟨h.cb, h.size, h.ok, fun i hi hn => h.keep i hi fun hm => hn (hmn i hm)⟩

/-- Emission that leaves the table alone. -/
theorem ReachB.grow {M : Nat → Prop} {b₀ b b' : CodeBuf} {o₀ o : Array UInt32}
    (h : ReachB M b₀ o₀ b o) (hg : Grew b b') : ReachB M b₀ o₀ b' o :=
  h.trans ⟨hg, Nat.le_refl _, fun hb hk => by
    obtain ⟨e, w⟩ := hg.ext hb hk.wf
    exact ⟨w, fun i hi => valid_of_ext e (hk.valid i hi)⟩, fun _ _ _ => rfl⟩

/-- A fresh id. -/
theorem ReachB.push {M : Nat → Prop} {b₀ b : CodeBuf} {o₀ o : Array UInt32}
    (h : ReachB M b₀ o₀ b o) : ReachB M b₀ o₀ b (o.push 0) :=
  h.trans ⟨inferInstance, by rw [Array.size_push]; omega, fun _ hk => ⟨hk.wf, fun i hi => by
    rw [Array.size_push] at hi
    by_cases hlt : i < o.size
    · rw [push_get!_of_lt hlt]; exact hk.valid i hlt
    · have : i = o.size := by omega
      subst this
      rw [push_get!_eq]; exact valid_zero _⟩, fun i hi _ => push_get!_of_lt hi⟩

theorem set!_size (xs : Array UInt32) (i : Nat) (v : UInt32) : (xs.set! i v).size = xs.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- A label bound at the cursor, whose id is new or in `M`, with more code behind it. -/
theorem ReachB.bind {M : Nat → Prop} {b₀ b b' : CodeBuf} {o₀ o : Array UInt32} {id : Nat}
    (h : ReachB M b₀ o₀ b o) (hid : id < o₀.size → M id) (hg : Grew b b') :
    ReachB M b₀ o₀ b' (o.set! id b.bytes.size.toUInt32) := by
  have hbind : ReachB M b₀ o₀ b (o.set! id b.bytes.size.toUInt32) := by
    refine ⟨h.cb, by rw [set!_size]; exact h.size, fun hb hk => ⟨(h.ok hb hk).wf, fun i hi => ?_⟩,
      fun i hi hm => ?_⟩
    · rw [set!_size] at hi
      by_cases hti : id = i
      · subst hti
        rw [set!_get!_eq _ hi, toUInt32_toNat_of_lt hb]
        exact valid_of_cursor (h.ok hb hk).wf (X64Ext.refl _)
      · rw [set!_get!_ne _ hti]; exact (h.ok hb hk).valid i hi
    · by_cases hti : id = i
      · subst hti; exact absurd (hid hi) hm
      · rw [set!_get!_ne _ hti]; exact h.keep i hi hm
  exact hbind.grow hg

/-! ## States -/

/-- `t` was reached from `s` by emission that rebinds only the ids of `s` in `M`. -/
structure Reach (M : Nat → Prop) (s t : EmitState) : Prop where
  tab     : ReachB M s.cb s.targetOffs t.cb t.targetOffs
  targets : t.targets = s.targets

theorem Reach.refl (M : Nat → Prop) (s : EmitState) : Reach M s s := ⟨.refl M _ _, rfl⟩

theorem Reach.trans {M : Nat → Prop} {s t u : EmitState} (h₁ : Reach M s t) (h₂ : Reach M t u) :
    Reach M s u := ⟨h₁.tab.trans h₂.tab, h₂.targets.trans h₁.targets⟩

theorem Reach.mono {M N : Nat → Prop} {s t : EmitState} (h : Reach M s t)
    (hmn : ∀ i, M i → N i) : Reach N s t := ⟨h.tab.mono hmn, h.targets⟩

theorem Reach.code {M : Nat → Prop} {s t : EmitState} (h : Reach M s t)
    (f : CodeBuf → CodeBuf) (hf : ∀ b, Grew b (f b)) : Reach M s (t.withCb f) := by
  refine ⟨?_, by rw [withCb_tasks]; exact h.targets⟩
  rw [withCb_cb, withCb_tasks]
  exact h.tab.grow (hf _)

/-- A fixed label. -/
theorem Reach.mark {M : Nat → Prop} {s t : EmitState} (h : Reach M s t)
    (hskip : s.targets.skip = 0) (tid : UInt32) (hm : M tid.toNat) :
    Reach M s (t.markTargetHere tid) := by
  refine ⟨?_, by rw [markTargetHere_targets]; exact h.targets⟩
  rw [markTargetHere_cb, mark_offs _ _ (by rw [h.targets]; exact hskip)]
  exact h.tab.bind (fun _ => hm) (Grew.refl _)

/-! ## The shared cold stepper

Every label of the stepper is an id it allocated, so no id of the caller is rebound. The pairs
of buffer and table are walked by instance resolution, one label operation at a time. -/

/-- A table that only got longer. -/
class Longer (o o' : Array UInt32) : Prop where
  le : o.size ≤ o'.size

/-- The pair `q` was reached from `p` without rebinding an id of `p`. -/
class WalkP (p q : CodeBuf × Array UInt32) : Prop where
  size  : p.2.size ≤ q.2.size
  reach : q.2.size < 2 ^ 32 → ReachB (fun _ => False) p.1 p.2 q.1 q.2

theorem WalkP.trans {p q r : CodeBuf × Array UInt32} (h₁ : WalkP p q) (h₂ : WalkP q r) :
    WalkP p r :=
  ⟨Nat.le_trans h₁.size h₂.size, fun hs =>
    (h₁.reach (Nat.lt_of_le_of_lt h₂.size hs)).trans (h₂.reach hs)⟩

theorem recordTarget_snd_size (b : CodeBuf) (o : Array UInt32) (id : UInt32) :
    (b.recordTarget o id).2.size = o.size := by
  rw [CodeBuf.recordTarget_eq]; exact set!_size _ _ _

instance Longer.refl (o : Array UInt32) : Longer o o := ⟨Nat.le_refl _⟩

instance longer_alloc {o₀ : Array UInt32} (o : Array UInt32) [h : Longer o₀ o] :
    Longer o₀ (allocLbl o).2 :=
  ⟨Nat.le_trans h.le (by simp [allocLbl])⟩

instance longer_record {o₀ : Array UInt32} (b : CodeBuf) (o : Array UInt32) (id : UInt32)
    [h : Longer o₀ o] : Longer o₀ (b.recordTarget o id).2 :=
  ⟨by rw [recordTarget_snd_size]; exact h.le⟩

/-- A label whose id is not one of the first `n`. -/
class Fresh (n : Nat) (o : Array UInt32) (id : UInt32) : Prop where
  ge : o.size < 2 ^ 32 → n ≤ id.toNat

instance fresh_alloc {o₀ o : Array UInt32} (oₖ : Array UInt32) [h₀ : Longer o₀ oₖ]
    [h : Longer (allocLbl oₖ).2 o] : Fresh o₀.size o (allocLbl oₖ).1 where
  ge := fun hs => by
    have h1 := h.le
    have h2 : (allocLbl oₖ).2.size = oₖ.size + 1 := by simp [allocLbl]
    have h3 : (allocLbl oₖ).1.toNat = oₖ.size := toUInt32_toNat_of_lt (by omega)
    rw [h3]; exact h₀.le

instance walkP_base {b₀ : CodeBuf} {o₀ : Array UInt32} (b : CodeBuf) [h : Grew b₀ b] :
    WalkP (b₀, o₀) (b, o₀) :=
  ⟨Nat.le_refl _, fun _ => (ReachB.refl _ b₀ o₀).grow h⟩

instance walkP_alloc {p : CodeBuf × Array UInt32} (b : CodeBuf) (o : Array UInt32)
    [h : WalkP p (b, o)] : WalkP p (b, (allocLbl o).2) where
  size := Nat.le_trans h.size (by simp [allocLbl])
  reach := fun hs => (h.reach (Nat.lt_of_le_of_lt (by simp [allocLbl]) hs)).push

/-- More code behind a pair. -/
instance walkP_code {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (b : CodeBuf)
    [h : WalkP p q] [hg : Grew q.1 b] : WalkP p (b, q.2) :=
  ⟨h.size, fun hs => (h.reach hs).grow hg⟩

instance walkP_record {b₀ : CodeBuf} {o₀ : Array UInt32} (b : CodeBuf) (o : Array UInt32)
    (id : UInt32) [h : WalkP (b₀, o₀) (b, o)] [hf : Fresh o₀.size o id] :
    WalkP (b₀, o₀) (b.recordTarget o id) where
  size := by rw [recordTarget_snd_size]; exact h.size
  reach := fun hs => by
    rw [recordTarget_snd_size] at hs
    rw [CodeBuf.recordTarget_eq]
    exact (h.reach hs).bind (fun hlt => absurd hlt (Nat.not_lt.mpr (hf.ge hs))) (Grew.refl _)

instance grew_record {b₀ : CodeBuf} (b : CodeBuf) (o : Array UInt32) (id : UInt32)
    [h : Grew b₀ b] : Grew b₀ (b.recordTarget o id).1 := by
  rw [CodeBuf.recordTarget_eq]; exact h

theorem walkP_coldCase_self (b₀ : CodeBuf) (o₀ : Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) (hb : ∀ b, Grew b (body b)) :
    WalkP (b₀, o₀) (emitX64ColdCase (b₀, o₀) tag body done) := by
  unfold emitX64ColdCase
  dsimp only
  haveI : Grew b₀ (body (emitJccFixup (emitAlu32ri32 b₀ .cmp rax (Int32.ofInt tag.toNat)) .ne
      (allocLbl o₀).1)) := (inferInstance : Grew b₀ (emitJccFixup _ _ _)).trans (hb _)
  infer_instance

/-- A composite step known from its own start, as an instance from any earlier pair. -/
instance walkP_coldCase {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) [h : WalkP p q] [hb : ∀ b, Grew b (body b)] :
    WalkP p (emitX64ColdCase q tag body done) :=
  h.trans (walkP_coldCase_self q.1 q.2 tag body done hb)

instance walkP_ite {p x y : CodeBuf × Array UInt32} {c : Prop} [Decidable c]
    [h1 : WalkP p x] [h2 : WalkP p y] : WalkP p (if c then x else y) := by
  split <;> assumption

/-- The table of a pair reached later. -/
instance longer_coldCase {o₀ : Array UInt32} (q : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) [h : Longer o₀ q.2] :
    Longer o₀ (emitX64ColdCase q tag body done).2 :=
  ⟨by simpa [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq, Array.set!_eq_setIfInBounds]
        using Nat.le_succ_of_le h.le⟩

instance longer_ite {o₀ : Array UInt32} {x y : CodeBuf × Array UInt32} {c : Prop} [Decidable c]
    [h1 : Longer o₀ x.2] [h2 : Longer o₀ y.2] : Longer o₀ (if c then x else y).2 := by
  split <;> assumption

theorem walkP_alu64Cases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 : UInt32) :
    WalkP (b₀, o₀) (emitX64ColdAlu64Cases (b₀, o₀) l1 l2 l3) := by
  unfold emitX64ColdAlu64Cases; dsimp only; infer_instance

theorem walkP_alu32Cases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 : UInt32) :
    WalkP (b₀, o₀) (emitX64ColdAlu32Cases (b₀, o₀) l1 l2 l3) := by
  unfold emitX64ColdAlu32Cases; dsimp only; infer_instance

theorem walkP_memCases (b₀ : CodeBuf) (o₀ : Array UInt32) (l1 l2 l3 l4 l5 l6 l7 : UInt32) :
    WalkP (b₀, o₀) (emitX64ColdMemAndEndianCases (b₀, o₀) l1 l2 l3 l4 l5 l6 l7) := by
  unfold emitX64ColdMemAndEndianCases; dsimp only; infer_instance

theorem walkP_jccDispatch (b₀ : CodeBuf) (o₀ : Array UInt32) (is32 : Bool) (l1 l2 : UInt32) :
    WalkP (b₀, o₀) (emitX64ColdJccDispatch (b₀, o₀) is32 l1 l2) := by
  unfold emitX64ColdJccDispatch; simp only [List.foldl]; infer_instance

instance walkP_alu64 {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32)
    (l1 l2 l3 : UInt32) [h : WalkP p q] : WalkP p (emitX64ColdAlu64Cases q l1 l2 l3) :=
  h.trans (walkP_alu64Cases q.1 q.2 l1 l2 l3)

instance walkP_alu32 {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32)
    (l1 l2 l3 : UInt32) [h : WalkP p q] : WalkP p (emitX64ColdAlu32Cases q l1 l2 l3) :=
  h.trans (walkP_alu32Cases q.1 q.2 l1 l2 l3)

instance walkP_mem {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32)
    (l1 l2 l3 l4 l5 l6 l7 : UInt32) [h : WalkP p q] :
    WalkP p (emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7) :=
  h.trans (walkP_memCases q.1 q.2 l1 l2 l3 l4 l5 l6 l7)

instance walkP_jcc {p : CodeBuf × Array UInt32} (q : CodeBuf × Array UInt32) (is32 : Bool)
    (l1 l2 : UInt32) [h : WalkP p q] : WalkP p (emitX64ColdJccDispatch q is32 l1 l2) :=
  h.trans (walkP_jccDispatch q.1 q.2 is32 l1 l2)

instance longer_jcc {o₀ : Array UInt32} (q : CodeBuf × Array UInt32) (is32 : Bool)
    (l1 l2 : UInt32) [h : Longer o₀ q.2] : Longer o₀ (emitX64ColdJccDispatch q is32 l1 l2).2 :=
  ⟨Nat.le_trans h.le (walkP_jccDispatch q.1 q.2 is32 l1 l2).size⟩

theorem walkP_midCases (bias : Nat) (b₀ : CodeBuf) (o₀ : Array UInt32) (mc : X64ColdMidConfig)
    (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) :
    WalkP (b₀, o₀) (emitX64ColdMidCases bias (b₀, o₀) mc l1 l2 l3 l4 l5 l6 l7 l8) := by
  unfold emitX64ColdMidCases; dsimp only; infer_instance

instance walkP_mid {p : CodeBuf × Array UInt32} (bias : Nat) (q : CodeBuf × Array UInt32)
    (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) [h : WalkP p q] :
    WalkP p (emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8) :=
  h.trans (walkP_midCases bias q.1 q.2 mc l1 l2 l3 l4 l5 l6 l7 l8)

instance longer_alu64 {o₀ : Array UInt32} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32)
    [h : Longer o₀ q.2] : Longer o₀ (emitX64ColdAlu64Cases q l1 l2 l3).2 :=
  ⟨Nat.le_trans h.le (walkP_alu64Cases q.1 q.2 l1 l2 l3).size⟩

instance longer_alu32 {o₀ : Array UInt32} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32)
    [h : Longer o₀ q.2] : Longer o₀ (emitX64ColdAlu32Cases q l1 l2 l3).2 :=
  ⟨Nat.le_trans h.le (walkP_alu32Cases q.1 q.2 l1 l2 l3).size⟩

instance longer_mem {o₀ : Array UInt32} (q : CodeBuf × Array UInt32)
    (l1 l2 l3 l4 l5 l6 l7 : UInt32) [h : Longer o₀ q.2] :
    Longer o₀ (emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7).2 :=
  ⟨Nat.le_trans h.le (walkP_memCases q.1 q.2 l1 l2 l3 l4 l5 l6 l7).size⟩

instance longer_mid {o₀ : Array UInt32} (bias : Nat) (q : CodeBuf × Array UInt32)
    (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) [h : Longer o₀ q.2] :
    Longer o₀ (emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8).2 :=
  ⟨Nat.le_trans h.le (walkP_midCases bias q.1 q.2 mc l1 l2 l3 l4 l5 l6 l7 l8).size⟩

/-- **The shared stepper rebinds no id of its caller.** -/
theorem walkP_core (b₀ : CodeBuf) (o₀ : Array UInt32) (pool tl ts epi : UInt32)
    (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    WalkP (b₀, o₀) (emitX64ColdStepperCore b₀ o₀ pool tl ts epi mid dict bias) := by
  unfold emitX64ColdStepperCore
  cases mid <;> dsimp only <;> infer_instance

#trjitt_verify_axioms walkP_core

/-! ## The phases behind the stubs -/

section TailPhases

variable {ir : PackedIrProg} {inp : X64Stream.Input}

theorem Reach.step {M N : Nat → Prop} {s t : EmitState} (h : Reach M s t)
    (hmn : ∀ i, M i → N i) : Reach N s t := h.mono hmn

theorem skip_drv (ir : PackedIrProg) (inp : X64Stream.Input) : (drvTargets ir inp).skip = 0 := rfl

/-- A label followed by code. -/
theorem reach_label (st : EmitState) (hs : st.targets.skip = 0) (tid : UInt32)
    (f : CodeBuf → CodeBuf) (hf : ∀ b, Grew b (f b)) :
    Reach (· = tid.toNat) st ((st.markTargetHere tid).withCb f) :=
  ((Reach.refl (fun i => i = tid.toNat) st).mark hs tid rfl).code f hf

theorem reach_overrun (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).overrunStub.toNat) st (overrunPhase ir inp st) := by
  let t := drvTargets ir inp
  let shift := runtimeShift st t inp.info.hasCallReg
  -- The growth argument is independent of the scan of earlier fixups.
  exact reach_label st hs t.overrunStub
    (fun b => alignCodeBuf (emitOverrun b ir.numSlots t) shift.1 32 epilogueLead (min 85 shift.2))
    (fun b => @grew_alignCodeBuf b (emitOverrun b ir.numSlots t) shift.1 32 epilogueLead
      (min 85 shift.2) (@grew_emitOverrun b b ir.numSlots t (Grew.refl b)))

#trjitt_verify_axioms reach_overrun

theorem reach_epilogue (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).epilogueCommon.toNat) st (epiloguePhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_faultShared (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).faultShared.toNat) st (faultSharedPhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_tested (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).epilogueTested.toNat) st (testedPhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_oocPure (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).oocPureShared.toNat) st (oocPurePhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_refresh (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).refreshWinTables.toNat) st (refreshPhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_load (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).translateLoad.toNat) st (loadPhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_store (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).translateStore.toNat) st (storePhase ir inp st) :=
  reach_label st hs _ _ (by infer_instance)

theorem reach_ite {M : Nat → Prop} {s t : EmitState} {c : Prop} [Decidable c]
    (h : Reach M s t) : Reach M s (if c then t else s) := by
  split
  · exact h
  · exact Reach.refl _ _

theorem reach_syscall (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).syscallTramp.toNat) st (syscallPhase ir inp st) := by
  unfold syscallPhase
  refine reach_ite ?_
  exact (((Reach.refl (· = (drvTargets ir inp).syscallTramp.toNat) st).code
    (fun b => emitSyscallOoc b (drvTargets ir inp)) (fun _ => inferInstance)).mark hs
    (drvTargets ir inp).syscallTramp rfl).code _ (fun _ => inferInstance)

theorem reach_extLoad (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).winExtLoad.toNat) st (extLoadPhase ir inp st) :=
  reach_ite (reach_label st hs _ _ (by infer_instance))

theorem reach_extStore (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).winExtStore.toNat) st (extStorePhase ir inp st) :=
  reach_ite (reach_label st hs _ _ (by infer_instance))

theorem reach_runEntry (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).coldDeoptStepShared.toNat) st (runEntryPhase ir inp st) :=
  reach_ite (reach_label st hs _ _ (by infer_instance))

theorem reach_midEntry (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).coldMidShared.toNat) st (midEntryPhase ir inp st) :=
  reach_ite (reach_label st hs _ _ (by infer_instance))

theorem reach_core (runs : Bool) (st : EmitState) (hs : st.targets.skip = 0)
    (hsize : (corePhase ir inp runs st).targetOffs.size < 2 ^ 32) :
    Reach (· = (drvTargets ir inp).coldStepCore.toNat) st (corePhase ir inp runs st) := by
  unfold corePhase at hsize ⊢
  split
  · rename_i hc
    simp only [hc, ↓reduceIte] at hsize
    have hm := (Reach.refl (· = (drvTargets ir inp).coldStepCore.toNat) st).mark hs
      (drvTargets ir inp).coldStepCore rfl
    revert hsize hm
    generalize st.markTargetHere (drvTargets ir inp).coldStepCore = m
    intro hsize hm
    rcases m with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    refine hm.trans ⟨?_, rfl⟩
    exact ((walkP_core _ _ _ _ _ _ _ _ _).reach hsize).mono (fun _ h => h.elim)
  · exact Reach.refl _ _

theorem reach_faultTable (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).faultTable.toNat) st (faultTablePhase ir inp st) :=
  reach_label st hs _ _ fun b =>
    grew_buf_array_foldl _ (fun b a h => by haveI := h; infer_instance) _ _ (Grew.refl b)

theorem reach_pool (st : EmitState) (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).coldRawPool.toNat) st (poolPhase ir inp st) := by
  unfold poolPhase
  dsimp only
  exact reach_label st hs _ _ (by infer_instance)

theorem reach_pcTable (d : Array UInt32) (e : UInt32) (m : Array UInt32) (st : EmitState)
    (hs : st.targets.skip = 0) :
    Reach (· = (drvTargets ir inp).pcTable.toNat) st (pcTablePhase ir inp d e m st) := by
  unfold pcTablePhase
  dsimp only
  split
  · refine reach_label st hs _ _ fun b => ?_
    simp only [Id.run_bind, Id.run_pure]
    refine forIn_range_inv (fun c : CodeBuf => Grew b c) _ _ _ ?_ ?_
    rotate_left
    · intro g s hs
      haveI := hs
      haveI : Grew b (b.emitByteArray
          (Trjitt.ElfReloc.zeroByteArray (4 * ((ir.numSlots + 255) / 256)))) := inferInstance
      simp only [Id.run_bind, Id.run_pure, stepVal]
      refine forIn_array_inv (fun c : CodeBuf => Grew b c) _ _ _ ?_ ?_
      rotate_left
      · intro v s2 hs2
        haveI := hs2
        simp only [Id.run_pure, stepVal]
        infer_instance
      refine forIn_range_inv (fun r : CodeBuf × Array UInt32 => Grew b r.1) _ _ _ ?_ ?_
      rotate_left
      · intro pc r hr
        haveI := hr
        simp only [Id.run_ite', Id.run_pure, apply_ite stepVal, stepVal_yield]
        infer_instance
      infer_instance
    infer_instance
  · exact (Reach.refl _ st).mark hs _ rfl

end TailPhases

#trjitt_verify_axioms reach_core
#trjitt_verify_axioms reach_pcTable

end Trjitt.Backend.X64DriverTotal
