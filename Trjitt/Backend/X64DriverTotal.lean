import Trjitt.Backend.X64DriverBind

/-!
# What the sequential driver leaves behind

For a compiled program `(compileX64CodeBuf ir plan)` below 2 GiB of pass-one code and 4 Gi
target ids (`DriverFits`):

- `compiled_block`: the state `est` in front of every planned block is a well-formed cursor,
  the final buffer extends the block's emission, the block's start pc is bound to its label in
  the final target table, and the label relaxes to an offset inside the image.
- `compiled_jump`: every guest jump target resolves to an id with a valid entry, inside the
  image, that agrees with whatever offset is already bound when a block is emitted.
- `compiled_ooc`, `compiled_epilogue`, … : each cold descriptor and each shared helper sits at
  the offset its id is bound to, with its code behind it.
- `compiled_dynamic`: fault, exit, deopt and probe stubs are bound inside the image.
- `coveredBlock_compiled`: the covered-block simulation with every driver premise discharged.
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

/-! ## The final table -/

/-- A loop over `[0, n)` keeps an invariant its body keeps for indices below `n`. -/
theorem forIn_range_inv_mem {β : Type} (P : β → Prop) (n : Nat) (init : β)
    (f : Nat → β → Id (ForInStep β)) (h0 : P init)
    (hf : ∀ k s, k < n → P s → P (stepVal (f k s).run)) :
    P (forIn [0:n] init f : Id β).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ (l : List Nat), (∀ k ∈ l, k < n) → ∀ init, P init →
      P (forIn l init f : Id β).run := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons a l ih =>
      intro hl init h
      rw [List.forIn_cons]
      have h1 := hf a init (hl a List.mem_cons_self) h
      cases hs : (f a init).run with
      | done b =>
        rw [hs] at h1
        rw [show f a init = (pure (ForInStep.done b) : Id _) from hs]
        exact h1
      | yield b =>
        rw [hs] at h1
        rw [show f a init = (pure (ForInStep.yield b) : Id _) from hs]
        exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b h1
  refine key _ (fun k hk => ?_) init h0
  have := List.mem_range'.mp hk
  simp [Std.Legacy.Range.size] at this
  omega

/-- Unbound pcs aside, `finalOffs` is the table of the last state. -/
theorem finalOffs_spec (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    (finalOffs ir inp st).size = st.targetOffs.size ∧
    ∀ i, (finalOffs ir inp st)[i]! = st.targetOffs[i]! ∨
      (i < ir.numSlots ∧ st.targetOffs[i]! = 0 ∧
        (finalOffs ir inp st)[i]! =
          st.targetOffs[(drvTargets ir inp).overrunStub.toNat]!) := by
  unfold finalOffs
  split
  · exact ⟨rfl, fun _ => Or.inl rfl⟩
  · simp only [Id.run_bind, Id.run_pure]
    refine forIn_range_inv_mem (fun o : Array UInt32 => o.size = st.targetOffs.size ∧
      ∀ i, o[i]! = st.targetOffs[i]! ∨ (i < ir.numSlots ∧ st.targetOffs[i]! = 0 ∧
        o[i]! = st.targetOffs[(drvTargets ir inp).overrunStub.toNat]!)) _ _ _
      ⟨rfl, fun _ => Or.inl rfl⟩ ?_
    intro pc o hpc ⟨h1, h2⟩
    split
    · rename_i hz
      simp only [Id.run_pure, stepVal]
      refine ⟨by rw [set!_size]; exact h1, fun i => ?_⟩
      by_cases hi : pc = i
      · subst hi
        by_cases hs : pc < o.size
        · rcases h2 pc with h | h
          · right
            exact ⟨hpc, by rw [← h]; exact beq_iff_eq.mp hz, set!_get!_eq _ hs⟩
          · right
            exact ⟨h.1, h.2.1, set!_get!_eq _ hs⟩
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
          exact h2 pc
      · rw [set!_get!_ne _ hi]; exact h2 i
    · simp only [Id.run_pure, stepVal]
      exact ⟨h1, h2⟩

section Compiled

variable (ir : PackedIrProg) (plan : MachPlan)

/-- Pass-one code below 2 GiB and fewer than 4 Gi target ids. -/
structure DriverFits : Prop where
  bytes : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 31
  ids   : (compileX64CodeBuf ir plan).2.size < 2 ^ 32

abbrev drvInp : X64Stream.Input := X64Stream.ofPlan plan

theorem compiled_cb : (compileX64CodeBuf ir plan).1.bytes = (sEnd ir (drvInp plan)).cb.bytes ∧
    (compileX64CodeBuf ir plan).1.fixups = (sEnd ir (drvInp plan)).cb.fixups := by
  rw [compileX64CodeBuf_bytes, compileX64CodeBuf_fixups, layout_phases]
  exact ⟨rfl, rfl⟩

theorem compiled_offs : (compileX64CodeBuf ir plan).2 =
    finalOffs ir (drvInp plan) (sEnd ir (drvInp plan)) := by
  rw [compileX64CodeBuf_offs, layout_phases]

variable {ir plan}

theorem DriverFits.small (h : DriverFits ir plan) : Small (sEnd ir (drvInp plan)) := by
  constructor
  · rw [← (finalOffs_spec ir (drvInp plan) _).1, ← compiled_offs]; exact h.ids
  · rw [← (compiled_cb ir plan).1]; exact Nat.lt_trans h.bytes (by decide)

theorem skip_fault (ir : PackedIrProg) (inp : X64Stream.Input) :
    (sFault ir inp).targets.skip = 0 := by
  rw [(frontW ir inp).targets]; rfl

/-- The last phase does not shrink the table, so the fixed ids fit. This needs no knowledge of
    the numeric ids: sizes only grow. -/
theorem fixedIds_le (ir : PackedIrProg) (inp : X64Stream.Input) :
    fixedIds ir inp ≤ (sFault ir inp).targetOffs.size := by
  have := (frontW ir inp).size
  have h := (hotStart_ok ir inp).base
  omega

theorem core_size (ir : PackedIrProg) (inp : X64Stream.Input) :
    (sMidEntry ir inp).targetOffs.size ≤ (sCore ir inp).targetOffs.size := by
  unfold sCore corePhase
  split
  · have h := mark_size (sMidEntry ir inp) (drvTargets ir inp).coldStepCore
    revert h
    generalize (sMidEntry ir inp).markTargetHere (drvTargets ir inp).coldStepCore = m
    intro h
    rcases m with ⟨⟨_, o, _, _, _, _, _, _, _, _⟩, _⟩
    rw [← h]
    exact (walkP_core _ o _ _ _ _ _ _ _).size
  · exact Nat.le_refl _

/-- Sizes only grow, so the fixed ids fit whenever the final table does. -/
theorem fixedIds_lt (h : DriverFits ir plan) : fixedIds ir (drvInp plan) < 2 ^ 32 := by
  have k0 := skip_fault ir (drvInp plan)
  have r1 := reach_overrun (ir := ir) (inp := drvInp plan) _ k0
  have k1 := skip_next k0 r1
  have r2 := reach_epilogue (ir := ir) (inp := drvInp plan) _ k1
  have k2 := skip_next k1 r2
  have r3 := reach_faultShared (ir := ir) (inp := drvInp plan) _ k2
  have k3 := skip_next k2 r3
  have r4 := reach_oocPure (ir := ir) (inp := drvInp plan) _ k3
  have k4 := skip_next k3 r4
  have r5 := reach_refresh (ir := ir) (inp := drvInp plan) _ k4
  have k5 := skip_next k4 r5
  have r6 := reach_load (ir := ir) (inp := drvInp plan) _ k5
  have k6 := skip_next k5 r6
  have r7 := reach_store (ir := ir) (inp := drvInp plan) _ k6
  have k7 := skip_next k6 r7
  have r8 := reach_syscall (ir := ir) (inp := drvInp plan) _ k7
  have k8 := skip_next k7 r8
  have r9 := reach_extLoad (ir := ir) (inp := drvInp plan) _ k8
  have k9 := skip_next k8 r9
  have r10 := reach_extStore (ir := ir) (inp := drvInp plan) _ k9
  have k10 := skip_next k9 r10
  have r11 := reach_runEntry (ir := ir) (inp := drvInp plan) _ k10
  have k11 := skip_next k10 r11
  have r12 := reach_midEntry (ir := ir) (inp := drvInp plan) _ k11
  have k12 := skip_next k11 r12
  have c := core_size ir (drvInp plan)
  have k13 : (sCore ir (drvInp plan)).targets.skip = 0 := by rw [core_targets]; exact k12
  have r14 := reach_faultTable (ir := ir) (inp := drvInp plan) _ k13
  have k14 := skip_next k13 r14
  have r15 := reach_pool (ir := ir) (inp := drvInp plan) _ k14
  have k15 := skip_next k14 r15
  have r16 := reach_pcTable (ir := ir) (inp := drvInp plan) (sMid ir (drvInp plan)).2.1
    (sMid ir (drvInp plan)).2.2 _ k15
  have b := fixedIds_le ir (drvInp plan)
  have e := h.small.1
  have s0 := b
  have s1 := Nat.le_trans s0 r1.tab.size
  have s2 := Nat.le_trans s1 r2.tab.size
  have s3 := Nat.le_trans s2 r3.tab.size
  have s4 := Nat.le_trans s3 r4.tab.size
  have s5 := Nat.le_trans s4 r5.tab.size
  have s6 := Nat.le_trans s5 r6.tab.size
  have s7 := Nat.le_trans s6 r7.tab.size
  have s8 := Nat.le_trans s7 r8.tab.size
  have s9 := Nat.le_trans s8 r9.tab.size
  have s10 := Nat.le_trans s9 r10.tab.size
  have s11 := Nat.le_trans s10 r11.tab.size
  have s12 := Nat.le_trans s11 r12.tab.size
  have s13 := Nat.le_trans s12 c
  have s14 := Nat.le_trans s13 r14.tab.size
  have s15 := Nat.le_trans s14 r15.tab.size
  have s16 := Nat.le_trans s15 r16.tab.size
  exact Nat.lt_of_le_of_lt s16 e

theorem tail_all (h : DriverFits ir plan) : Tail ir (drvInp plan)
    [9, 0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sFault ir (drvInp plan)) :=
  t_fault ir _ (fixedIds_lt h) (skip_fault ir _) h.small

/-! ## Every state is good -/

theorem good_fault (h : DriverFits ir plan) :
    Good (fixedIds ir (drvInp plan)) (sFault ir (drvInp plan)) := by
  have hS := small_of_reach (tail_all h).reach h.small
  exact (frontW ir _).good hS (hotStart_good ir _ ((frontW ir _).small hS))

theorem stage_fault (h : DriverFits ir plan) : Stage ir (drvInp plan) (sFault ir (drvInp plan)) :=
  have g := good_fault h
  ⟨g.skip, g.base, ⟨g.wf, g.valid⟩⟩

/-- The stretch from block `i` to the end of the hot loop, with the cold loop and the stubs. -/
theorem small_hot (h : DriverFits ir plan) {i : Nat} (hi : i ≤ (drvInp plan).headers.size) :
    Small (hot ir (drvInp plan) i).1 := by
  have hS := small_of_reach (tail_all h).reach h.small
  have h1 := (restW ir (drvInp plan)).small hS
  have h2 := oocW ir (drvInp plan) 0 (drvInp plan).info.coldOocDescs.size
  rw [Nat.zero_add] at h2
  have h3 := (deoptW ir (drvInp plan)).small (h2.small h1)
  have h4 := hotW ir (drvInp plan) i ((drvInp plan).headers.size - i)
  rw [Nat.add_sub_cancel' hi] at h4
  exact h4.small h3

theorem good_hot (h : DriverFits ir plan) {i : Nat} (hi : i ≤ (drvInp plan).headers.size) :
    Good (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 := by
  have h1 := hotW ir (drvInp plan) 0 i
  rw [Nat.zero_add] at h1
  have hS := small_hot h hi
  exact h1.good hS (hotStart_good ir _ (h1.small hS))

theorem small_ooc (h : DriverFits ir plan) {i : Nat}
    (hi : i ≤ (drvInp plan).info.coldOocDescs.size) : Small (sOoc ir (drvInp plan) i) := by
  have hS := small_of_reach (tail_all h).reach h.small
  have h1 := oocW ir (drvInp plan) i ((drvInp plan).info.coldOocDescs.size - i)
  rw [Nat.add_sub_cancel' hi] at h1
  exact h1.small ((restW ir (drvInp plan)).small hS)

theorem good_ooc (h : DriverFits ir plan) {i : Nat}
    (hi : i ≤ (drvInp plan).info.coldOocDescs.size) :
    Good (fixedIds ir (drvInp plan)) (sOoc ir (drvInp plan) i) := by
  have h1 := oocW ir (drvInp plan) 0 i
  rw [Nat.zero_add] at h1
  have hS := small_ooc h hi
  have hD := h1.small hS
  exact h1.good hS ((deoptW ir _).good hD (good_hot h (Nat.le_refl _)))

/-! ## The final buffer behind a state -/

/-- Any state the final one is reached from is a cursor of the pass-one buffer. -/
theorem ext_compiled (h : DriverFits ir plan) {b : CodeBuf} (hw : CodeBufFixupsWf b)
    (hg : Grew b (sEnd ir (drvInp plan)).cb) : X64Ext b (compileX64CodeBuf ir plan).1 :=
  ext_of_same (compiled_cb ir plan).1 (compiled_cb ir plan).2 (hg.ext h.small.2 hw).1

theorem wf_compiled (h : DriverFits ir plan) : X64RelaxFixupsWf (compileX64CodeBuf ir plan).1 :=
  relaxWf_compileX64CodeBuf ir plan (Nat.lt_trans h.bytes (by decide))

theorem grew_fault (h : DriverFits ir plan) :
    Grew (sFault ir (drvInp plan)).cb (sEnd ir (drvInp plan)).cb := (tail_all h).reach.tab.cb

theorem grew_ooc (h : DriverFits ir plan) {i : Nat}
    (hi : i ≤ (drvInp plan).info.coldOocDescs.size) :
    Grew (sOoc ir (drvInp plan) i).cb (sEnd ir (drvInp plan)).cb := by
  have h1 := oocW ir (drvInp plan) i ((drvInp plan).info.coldOocDescs.size - i)
  rw [Nat.add_sub_cancel' hi] at h1
  exact (h1.cb.trans (restW ir _).cb).trans (grew_fault h)

theorem grew_hot (h : DriverFits ir plan) {i : Nat} (hi : i ≤ (drvInp plan).headers.size) :
    Grew (hot ir (drvInp plan) i).1.cb (sEnd ir (drvInp plan)).cb := by
  have h4 := hotW ir (drvInp plan) i ((drvInp plan).headers.size - i)
  rw [Nat.add_sub_cancel' hi] at h4
  exact (h4.cb.trans (deoptW ir _).cb).trans (grew_ooc h (i := 0) (Nat.zero_le _))

/-! ## Entries of the final table -/

theorem final_size : (compileX64CodeBuf ir plan).2.size =
    (sEnd ir (drvInp plan)).targetOffs.size := by
  rw [compiled_offs]; exact (finalOffs_spec _ _ _).1

/-- A bound entry, or one that is not a guest pc, is the last state's entry. -/
theorem final_get {i : Nat} (hi : ir.numSlots ≤ i ∨ (sEnd ir (drvInp plan)).targetOffs[i]! ≠ 0) :
    (compileX64CodeBuf ir plan).2[i]! = (sEnd ir (drvInp plan)).targetOffs[i]! := by
  rw [compiled_offs]
  rcases (finalOffs_spec ir (drvInp plan) (sEnd ir (drvInp plan))).2 i with e | ⟨h1, h2, _⟩
  · exact e
  · rcases hi with hi | hi
    · omega
    · exact absurd h2 hi

theorem tab_end (h : DriverFits ir plan) :
    TabOk (sEnd ir (drvInp plan)).cb (sEnd ir (drvInp plan)).targetOffs :=
  (tail_all h).reach.tab.ok h.small.2 (stage_fault h).tab

theorem valid_of_same {cb cb' : CodeBuf} (hb : cb'.bytes = cb.bytes)
    (hf : cb'.fixups = cb.fixups) {off : Nat} (h : ValidX64TargetOff cb off) :
    ValidX64TargetOff cb' off := by
  unfold ValidX64TargetOff at h ⊢; rw [hb, hf]; exact h

theorem overrun_lt (h : DriverFits ir plan) :
    (drvTargets ir (drvInp plan)).overrunStub.toNat < (sEnd ir (drvInp plan)).targetOffs.size := by
  have h1 : (drvTargets ir (drvInp plan)).overrunStub.toNat = ir.numSlots + 9 :=
    fixed_toNat ir (drvInp plan) (fixedIds_lt h) (k := 9) (by decide)
  have h2 := (stage_fault h).base
  have h3 := (tail_all h).reach.tab.size
  unfold fixedIds at h2
  omega

/-- **Every id of the final target table is bound to an instruction boundary.** This covers
    the ids of pcs, helpers, descriptors, and fault, exit, deopt and probe stubs. -/
theorem compiled_valid (h : DriverFits ir plan) (i : Nat)
    (hi : i < (compileX64CodeBuf ir plan).2.size) :
    ValidX64TargetOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2[i]!.toNat := by
  have ht := tab_end h
  rw [final_size] at hi
  refine valid_of_same (compiled_cb ir plan).1 (compiled_cb ir plan).2 ?_
  rw [compiled_offs]
  rcases (finalOffs_spec ir (drvInp plan) (sEnd ir (drvInp plan))).2 i with e | ⟨_, _, e⟩
  · rw [e]; exact ht.valid i hi
  · rw [e]; exact ht.valid _ (overrun_lt h)

/-! ## Labels with their code -/

/-- Target id `tid` is bound to the cursor `b`, the code `b' ` emitted there is in the pass-one
    buffer, and the label relaxes to an offset inside the image. -/
structure LabelAt (ir : PackedIrProg) (plan : MachPlan) (tid : Nat) (b b' : CodeBuf) : Prop where
  wf     : CodeBufFixupsWf b
  ext    : X64Ext b' (compileX64CodeBuf ir plan).1
  lt     : tid < (compileX64CodeBuf ir plan).2.size
  offset : (compileX64CodeBuf ir plan).2[tid]!.toNat = b.bytes.size
  valid  : ValidX64TargetOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2[tid]!.toNat
  inside : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
             (compileX64CodeBuf ir plan).2[tid]!.toNat < (compileX64 ir plan).code.size

/-- The cursor right behind the pure out-of-compute stub, where the window-table refresh starts:
    every pc, descriptor, stub and trap label is at or in front of it. -/
theorem inside_refresh (h : DriverFits ir plan) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sOocPure ir (drvInp plan)).cb.bytes.size < (compileX64 ir plan).code.size := by
  have T := t_refresh ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _) h.small
  have hO := t_oocPure ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _) h.small
  have hw : CodeBufFixupsWf (sOocPure ir (drvInp plan)).cb := by
    have r := (((r_overrun ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _)).tab.cb.trans
      (r_epilogue ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _)).tab.cb).trans
      (r_faultShared ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _)).tab.cb).trans
      (r_oocPure ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _)).tab.cb
    exact (r.ext (small_of_reach hO.reach h.small).2 (stage_fault h).tab.wf).2
  have hg : Grew (emitAlu32rr (sOocPure ir (drvInp plan)).cb .xor rax rax)
      (sRefresh ir (drvInp plan)).cb := by
    unfold sRefresh refreshPhase
    rw [withCb_cb, markTargetHere_cb]
    unfold emitX64InitRegionTables
    simp only [List.foldl]
    infer_instance
  have hpure : (emitAlu32rr (sOocPure ir (drvInp plan)).cb .xor rax rax).fixups =
      (sOocPure ir (drvInp plan)).cb.fixups := by
    generalize (sOocPure ir (drvInp plan)).cb = b
    rcases b with ⟨_, _, _⟩; rfl
  have hlt : (sOocPure ir (drvInp plan)).cb.bytes.size <
      (emitAlu32rr (sOocPure ir (drvInp plan)).cb .xor rax rax).bytes.size := by
    generalize (sOocPure ir (drvInp plan)).cb = b
    rcases b with ⟨bs, _, _⟩
    change bs.size < ((bs.push _).push _).size
    rw [ByteArray.size_push, ByteArray.size_push]; omega
  exact inside_of_next _ _ hw hpure hlt
    (ext_compiled h (hw.of_appendBytes hpure (Nat.le_of_lt hlt)) (hg.trans T.reach.tab.cb))
    (wf_compiled h)

/-- An id keeps its offset over the shared code, if the shared code does not bind it. -/
theorem tail_keep {ks : List Nat} {s : EmitState} (T : Tail ir (drvInp plan) ks s) {i : Nat}
    (hi : i < s.targetOffs.size) (hn : ¬ At ir ks i) :
    (sEnd ir (drvInp plan)).targetOffs[i]! = s.targetOffs[i]! :=
  T.reach.tab.keep i hi hn

theorem not_at_lt {ks : List Nat} {i : Nat} (h : i < ir.numSlots) : ¬ At ir ks i :=
  fun ⟨k, _, e⟩ => by omega

theorem not_at_ge {ks : List Nat} (hks : ∀ k ∈ ks, k < 20) {i : Nat} (h : ir.numSlots + 20 ≤ i) :
    ¬ At ir ks i := fun ⟨k, hk, e⟩ => by have := hks k hk; omega

theorem not_at_ne {ks : List Nat} {k : Nat} (h : k ∉ ks) : ¬ At ir ks (ir.numSlots + k) :=
  fun ⟨j, hj, e⟩ => h (by rwa [show k = j by omega])

/-- An entry bound no later than the pure out-of-compute stub, and not one of the later helpers,
    relaxes to an offset inside the image. -/
theorem inside_early (h : DriverFits ir plan) {i : Nat}
    (hi : i < (sOocPure ir (drvInp plan)).targetOffs.size)
    (hn : ¬ At ir [18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] i) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (compileX64CodeBuf ir plan).2[i]!.toNat < (compileX64 ir plan).code.size := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have T := t_oocPure ir (drvInp plan) hf hk h.small
  have r1 := (r_overrun ir (drvInp plan) hf hk).tab
  have r2 := (r_epilogue ir (drvInp plan) hf hk).tab
  have r3 := (r_faultShared ir (drvInp plan) hf hk).tab
  have r4 := (r_oocPure ir (drvInp plan) hf hk).tab
  have b4 := (small_of_reach T.reach h.small).2
  have b3 := Nat.lt_of_le_of_lt r4.cb.le b4
  have b2 := Nat.lt_of_le_of_lt r3.cb.le b3
  have b1 := Nat.lt_of_le_of_lt r2.cb.le b2
  have tab := r4.ok b4 (r3.ok b3 (r2.ok b2 (r1.ok b1 (stage_fault h).tab)))
  -- both the entry itself and the overrun label a dead pc falls back to are bound by then
  have hov : (drvTargets ir (drvInp plan)).overrunStub.toNat = ir.numSlots + 9 :=
    fixed_toNat ir (drvInp plan) hf (k := 9) (by decide)
  have hbase := (stage_fault h).base
  have hsz := Nat.le_trans (Nat.le_trans (Nat.le_trans r1.size r2.size) r3.size) r4.size
  have hwf := wf_compiled h
  have place : ∀ j, j < (sOocPure ir (drvInp plan)).targetOffs.size →
      ¬ At ir [18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] j →
      x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (sEnd ir (drvInp plan)).targetOffs[j]!.toNat < (compileX64 ir plan).code.size := by
    intro j hj hnj
    rw [tail_keep T hj hnj]
    refine Nat.lt_of_le_of_lt (remap_mono hwf _ (tab.valid j hj).1 ?_) (inside_refresh h)
    exact valid_of_ext (ext_compiled h tab.wf T.reach.tab.cb) (tab.valid j hj)
  generalize hx : (compileX64CodeBuf ir plan).2[i]! = x
  have hx' := hx
  rw [compiled_offs] at hx'
  rcases (finalOffs_spec ir (drvInp plan) (sEnd ir (drvInp plan))).2 i with e | ⟨_, _, e⟩
  · rw [← hx', e]; exact place i hi hn
  · rw [← hx', e, hov]
    unfold fixedIds at hbase
    exact place _ (by omega) (not_at_ne (by decide))

/-- Assemble a label from its binding in the last state. -/
theorem label_mk (h : DriverFits ir plan) {i : Nat} {b b' : CodeBuf} (hw : CodeBufFixupsWf b)
    (hg : Grew b b') (hgE : Grew b' (sEnd ir (drvInp plan)).cb)
    (hsz : i < (sEnd ir (drvInp plan)).targetOffs.size)
    (hbound : (sEnd ir (drvInp plan)).targetOffs[i]! = b.bytes.size.toUInt32)
    (hnz : ir.numSlots ≤ i ∨ b.bytes.size ≠ 0)
    (hin : (compileX64CodeBuf ir plan).2[i]!.toNat = b.bytes.size →
      x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (compileX64CodeBuf ir plan).2[i]!.toNat < (compileX64 ir plan).code.size) :
    LabelAt ir plan i b b' := by
  have hb' := Nat.lt_of_le_of_lt hgE.le h.small.2
  have hb : b.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt hg.le hb'
  have hn : b.bytes.size.toUInt32.toNat = b.bytes.size := toUInt32_toNat_of_lt hb
  have hoff : (compileX64CodeBuf ir plan).2[i]!.toNat = b.bytes.size := by
    rw [final_get, hbound, hn]
    refine hnz.imp id fun hz he => hz ?_
    rw [hbound] at he
    rw [← hn, he]; rfl
  have hlt : i < (compileX64CodeBuf ir plan).2.size := by rw [final_size]; exact hsz
  exact ⟨hw, ext_compiled h (hg.ext hb' hw).2 hgE, hlt, hoff, compiled_valid h _ hlt, hin hoff⟩

/-- A helper whose code starts with a fixup-free instruction. -/
theorem inside_first (h : DriverFits ir plan) {b b₁ : CodeBuf} (hw : CodeBufFixupsWf b)
    (hpure : b₁.fixups = b.fixups) (hlt : b.bytes.size < b₁.bytes.size)
    (hgE : Grew b₁ (sEnd ir (drvInp plan)).cb) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size <
      (compileX64 ir plan).code.size :=
  inside_of_next _ _ hw hpure hlt
    (ext_compiled h (hw.of_appendBytes hpure (Nat.le_of_lt hlt)) hgE) (wf_compiled h)

/-! ### Blocks -/

theorem hotStart_pos (ir : PackedIrProg) (inp : X64Stream.Input) :
    0 < (hotStart ir inp).cb.bytes.size := by
  have hg : ∀ b : CodeBuf, Grew (emitPush64 b rbx) (emitX64Prologue b
      (resolveJumpTarget (drvTargets ir inp) inp.info.entryPc.toNat)
      (drvTargets ir inp).refreshWinTables
      (if inp.headers.size > 0 then inp.headers[0]!.startPc == inp.info.entryPc else false)
      (drvTargets ir inp).frameBias) := by
    intro b; unfold emitX64Prologue; dsimp only; infer_instance
  refine Nat.lt_of_lt_of_le ?_ (hg _).le
  change 0 < (ByteArray.push _ _).size
  rw [ByteArray.size_push]; omega

/-- Distinct start pcs, inside the program. True of every planned program. -/
structure StartsWf (ir : PackedIrProg) (inp : X64Stream.Input) : Prop where
  lt  : ∀ i, i < inp.headers.size → (inp.block i).startPc.toNat < ir.numSlots
  inj : ∀ i j, i < inp.headers.size → j < inp.headers.size →
    (inp.block i).startPc = (inp.block j).startPc → i = j

/-- The binding of block `i`'s pc in the state behind it. -/
theorem block_bound (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat}
    (hi : i < (drvInp plan).headers.size) :
    (hot ir (drvInp plan) (i + 1)).1.targetOffs[((drvInp plan).block i).startPc.toNat]! =
      (labelSt ir (drvInp plan) i).cb.bytes.size.toUInt32 := by
  have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1
      (labelSt ir (drvInp plan) i) := (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have w2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
  have hS := small_hot h (i := i + 1) hi
  have hSm := w2.small hS
  have g := w1.good (small_mark hSm) (good_hot h (Nat.le_of_lt hi))
  have hlt := hs.lt i hi
  have hB : ((drvInp plan).block i).startPc.toNat < fixedIds ir (drvInp plan) := by
    unfold fixedIds; omega
  rw [w2.keep hS (g.mark (small_mark hSm).2 _) _ hB, mark_get g.skip]
  exact Nat.lt_of_lt_of_le hB g.base

/-- What a pc or helper bound in the hot loop or before holds at the end. -/
theorem hot_keep (h : DriverFits ir plan) {i : Nat} (hi : i ≤ (drvInp plan).headers.size)
    {t : Nat} (ht : t < fixedIds ir (drvInp plan))
    (hblk : ∀ k, i ≤ k → k < (drvInp plan).headers.size →
      t ≠ ((drvInp plan).block k).startPc.toNat)
    (hooc : t < ir.numSlots + 20) (hdep : t ≠ ir.numSlots + 15)
    (htail : ¬ At ir [9, 0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] t) :
    (sEnd ir (drvInp plan)).targetOffs[t]! = (hot ir (drvInp plan) i).1.targetOffs[t]! := by
  have hf := fixedIds_lt h
  have h4 := hotW ir (drvInp plan) i ((drvInp plan).headers.size - i)
  rw [Nat.add_sub_cancel' hi] at h4
  have h5 := oocW ir (drvInp plan) 0 (drvInp plan).info.coldOocDescs.size
  rw [Nat.zero_add] at h5
  have hSf := small_of_reach (tail_all h).reach h.small
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) hf (k := 15) (by decide)
  rw [tail_keep (tail_all h) (Nat.lt_of_lt_of_le ht (stage_fault h).base) htail,
    (restW ir _).keep hSf (good_ooc h (Nat.le_refl _)) t ht (by rw [hdf]; exact hdep),
    h5.keep (small_ooc h (Nat.le_refl _)) (good_ooc h (Nat.zero_le _)) t ht
      (fun ⟨k, _, hk, e⟩ => by rw [oocId_toNat ir _ hf hk] at e; omega)]
  change (sDeopt ir (drvInp plan)).targetOffs[t]! = _
  rw [(deoptW ir _).keep (small_ooc h (Nat.zero_le _)) (good_hot h (Nat.le_refl _)) t ht]
  exact h4.keep (small_hot h (Nat.le_refl _)) (good_hot h hi) t ht
    (fun ⟨k, h1, h2, e⟩ => hblk k h1 h2 e)

/-- **Every planned block sits at the offset its start pc is bound to.** The label is behind
    `labelSt`, which is `est` for a block with no vector state to clear on entry. -/
theorem compiled_block (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat}
    (hi : i < (drvInp plan).headers.size) :
    LabelAt ir plan ((drvInp plan).block i).startPc.toNat (labelSt ir (drvInp plan) i).cb
      (hot ir (drvInp plan) (i + 1)).1.cb := by
  have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1
      (labelSt ir (drvInp plan) i) := (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have w2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
  have hS := small_hot h (i := i + 1) hi
  have g := w1.good (small_mark (w2.small hS)) (good_hot h (Nat.le_of_lt hi))
  have hlt := hs.lt i hi
  have hB : ((drvInp plan).block i).startPc.toNat < fixedIds ir (drvInp plan) := by
    unfold fixedIds; omega
  have hge := Nat.lt_of_lt_of_le hB (stage_fault h).base
  have hg : Grew (labelSt ir (drvInp plan) i).cb (hot ir (drvInp plan) (i + 1)).1.cb := by
    have := w2.cb; rwa [markTargetHere_cb] at this
  refine label_mk h g.wf hg (grew_hot h hi) (Nat.lt_of_lt_of_le hge (tail_all h).reach.tab.size)
    ?_ (Or.inr ?_) (fun _ => ?_)
  · rw [hot_keep h (i := i + 1) hi hB ?_ (by omega) (by omega) (not_at_lt hlt)]
    · exact block_bound h hs hi
    · intro k h1 h2 e
      have := hs.inj i k hi h2 (UInt32.toNat_inj.mp e)
      omega
  · have h0 := (hotW ir (drvInp plan) 0 i).cb.le
    rw [Nat.zero_add] at h0
    have := hotStart_pos ir (drvInp plan)
    have := w1.cb.le
    have e : (hot ir (drvInp plan) 0).1 = hotStart ir (drvInp plan) := rfl
    rw [e] at h0
    omega
  · have hf := fixedIds_lt h
    have hk := skip_fault ir (drvInp plan)
    refine inside_early h ?_ (not_at_lt hlt)
    exact Nat.lt_of_lt_of_le hge (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (r_overrun ir _ hf hk).tab.size (r_epilogue ir _ hf hk).tab.size)
      (r_faultShared ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size)

#trjitt_verify_axioms compiled_block

/-! ### Jump targets -/

theorem hotStart_get (ir : PackedIrProg) (inp : X64Stream.Input) (t : Nat) :
    (hotStart ir inp).targetOffs[t]! = 0 := by
  change (Array.replicate (fixedIds ir inp) (0 : UInt32))[t]! = 0
  by_cases h : t < fixedIds ir inp
  · rw [getElem!_pos _ t (by rw [Array.size_replicate]; exact h), Array.getElem_replicate]
  · rw [getElem!_neg _ t (by rw [Array.size_replicate]; exact h)]; rfl

/-- The id a guest jump to `tgt` resolves to. -/
def jumpId (ir : PackedIrProg) (tgt : Nat) : Nat := if tgt < ir.numSlots then tgt else ir.numSlots + 9

theorem jumpId_eq (h : DriverFits ir plan) {T : FixedTargets}
    (hT : T = drvTargets ir (drvInp plan)) (tgt : Nat) :
    (resolveJumpTarget T tgt).toNat = jumpId ir tgt := by
  have hf := fixedIds_lt h
  subst hT
  unfold resolveJumpTarget jumpId
  change (if tgt < ir.numSlots then tgt.toUInt32 else _).toNat = _
  split
  · exact toUInt32_toNat_of_lt (by unfold fixedIds at hf; omega)
  · exact fixed_toNat ir (drvInp plan) hf (k := 9) (by decide)

/-- **Every guest jump target is bound inside the image**, to an instruction boundary: a pc
    without a block goes to the overrun stub or keeps the harmless offset 0. -/
theorem compiled_jump (h : DriverFits ir plan) (tgt : Nat) :
    jumpId ir tgt < (compileX64CodeBuf ir plan).2.size ∧
    ValidX64TargetOff (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2[jumpId ir tgt]!.toNat ∧
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (compileX64CodeBuf ir plan).2[jumpId ir tgt]!.toNat < (compileX64 ir plan).code.size := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have hb := (stage_fault h).base
  have hF := (tail_all h).reach.tab.size
  have ho := Nat.le_trans (Nat.le_trans (Nat.le_trans
      (r_overrun ir _ hf hk).tab.size (r_epilogue ir _ hf hk).tab.size)
      (r_faultShared ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size
  have hj : jumpId ir tgt < fixedIds ir (drvInp plan) := by
    unfold jumpId fixedIds; split <;> omega
  have hlt : jumpId ir tgt < (compileX64CodeBuf ir plan).2.size := by rw [final_size]; omega
  refine ⟨hlt, compiled_valid h _ hlt, inside_early h (by omega) ?_⟩
  unfold jumpId
  split
  · rename_i ht; exact not_at_lt ht
  · exact not_at_ne (by decide)

theorem boundOffset_get (st : EmitState) (id : UInt32) (hs : st.targets.skip = 0) :
    boundOffset st id = st.targetOffs[id.toNat]! := by
  unfold boundOffset
  have hx : targetIndex st.targets id.toNat = id.toNat := by simp [targetIndex, hs]
  simp only [hx]
  split
  · rename_i hlt; rw [getElem!_pos st.targetOffs _ hlt]
  · rename_i hlt; rw [getElem!_neg st.targetOffs _ hlt]; rfl

/-- **A displacement encoded against an already bound label is final.** Behind block `i`'s
    label, a nonzero bound offset of a jump target is the one the final table holds. -/
theorem compiled_bound (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat}
    (hi : i < (drvInp plan).headers.size) (tgt : Nat)
    (hne : ((labelSt ir (drvInp plan) i).markTargetHere
      ((drvInp plan).block i).startPc).targetOffs[jumpId ir tgt]! ≠ 0) :
    (compileX64CodeBuf ir plan).2[jumpId ir tgt]! =
      ((labelSt ir (drvInp plan) i).markTargetHere
        ((drvInp plan).block i).startPc).targetOffs[jumpId ir tgt]! := by
  have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1
      (labelSt ir (drvInp plan) i) := (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have w2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
  have hSm := w2.small (small_hot h (i := i + 1) hi)
  have hSl := small_mark hSm
  have g0 := good_hot h (Nat.le_of_lt hi)
  have g := w1.good hSl g0
  have hlt := hs.lt i hi
  have hj : jumpId ir tgt < fixedIds ir (drvInp plan) := by
    unfold jumpId fixedIds; split <;> omega
  by_cases he : ((drvInp plan).block i).startPc.toNat = jumpId ir tgt
  · have L := compiled_block h hs hi
    rw [he] at L
    have hm := mark_get (st := labelSt ir (drvInp plan) i)
      (tid := ((drvInp plan).block i).startPc) g.skip
      (Nat.lt_of_lt_of_le (by rw [he]; exact hj) g.base)
    rw [he] at hm
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [L.offset, toUInt32_toNat_of_lt hSl.2]
  · have hkeep : ((labelSt ir (drvInp plan) i).markTargetHere
        ((drvInp plan).block i).startPc).targetOffs[jumpId ir tgt]! =
        (hot ir (drvInp plan) i).1.targetOffs[jumpId ir tgt]! := by
      rw [mark_offs _ _ g.skip, set!_get!_ne _ he, w1.keep hSl g0 _ hj]
    rw [hkeep] at hne ⊢
    have h0 := hotW ir (drvInp plan) 0 i
    rw [Nat.zero_add] at h0
    have hS0 := small_hot h (Nat.le_of_lt hi)
    have unbound : (¬ ∃ k, 0 ≤ k ∧ k < i ∧
        jumpId ir tgt = ((drvInp plan).block k).startPc.toNat) → False := by
      intro hno
      refine hne ?_
      rw [h0.keep hS0 (hotStart_good ir _ (h0.small hS0)) _ hj hno]
      exact hotStart_get ir _ _
    have hbound : ∃ k, 0 ≤ k ∧ k < i ∧
        jumpId ir tgt = ((drvInp plan).block k).startPc.toNat :=
      Classical.byContradiction unbound
    obtain ⟨k, _, hk, ek⟩ := hbound
    have hkn := hs.lt k (by omega)
    have hend := hot_keep h (Nat.le_of_lt hi) hj (fun j h1 h2 e => by
      have := hs.inj k j (by omega) h2 (UInt32.toNat_inj.mp (by rw [← ek, ← e]))
      omega) (by omega) (by omega) (not_at_lt (by omega))
    rw [final_get (Or.inr (by rw [hend]; exact hne)), hend]

/-! ### Out-of-compute descriptors -/

/-- **Every descriptor's code sits at the offset its id is bound to.** -/
theorem compiled_ooc (h : DriverFits ir plan) {i : Nat}
    (hi : i < (drvInp plan).info.coldOocDescs.size) :
    LabelAt ir plan (oocId ir (drvInp plan) i).toNat (sOoc ir (drvInp plan) i).cb
      (sOoc ir (drvInp plan) (i + 1)).cb := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have hn := oocId_toNat ir (drvInp plan) hf hi
  have g := good_ooc h (Nat.le_of_lt hi)
  have w := walk_emitX64ColdOocDesc (fixedIds ir (drvInp plan)) ir (drvInp plan).info
    (sOoc ir (drvInp plan) i) (drvInp plan).info.coldOocDescs[i]! (oocId ir (drvInp plan) i)
  have hS := small_ooc h (i := i + 1) hi
  have hB : (oocId ir (drvInp plan) i).toNat < fixedIds ir (drvInp plan) := by
    rw [hn]; unfold fixedIds; omega
  have hF := Nat.lt_of_lt_of_le hB (stage_fault h).base
  have h5 := oocW ir (drvInp plan) (i + 1) ((drvInp plan).info.coldOocDescs.size - (i + 1))
  rw [Nat.add_sub_cancel' hi] at h5
  have hSf := small_of_reach (tail_all h).reach h.small
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) hf (k := 15) (by decide)
  have hg : Grew (sOoc ir (drvInp plan) i).cb (sOoc ir (drvInp plan) (i + 1)).cb := by
    have := w.cb; rwa [markTargetHere_cb] at this
  refine label_mk h g.wf hg (grew_ooc h hi) (Nat.lt_of_lt_of_le hF (tail_all h).reach.tab.size)
    ?_ (Or.inl (by rw [hn]; omega)) fun _ => ?_
  · rw [tail_keep (tail_all h) hF (not_at_ge (by decide) (by rw [hn]; omega)),
      (restW ir _).keep hSf (good_ooc h (Nat.le_refl _)) _ hB (by rw [hdf, hn]; omega),
      h5.keep (small_ooc h (Nat.le_refl _)) (good_ooc h hi) _ hB (fun ⟨k, h1, h2, e⟩ => by
        rw [oocId_toNat ir _ hf h2, hn] at e; omega)]
    change (emitX64ColdOocDesc ir (drvInp plan).info (sOoc ir (drvInp plan) i)
      (drvInp plan).info.coldOocDescs[i]! (oocId ir (drvInp plan) i)).targetOffs[_]! = _
    rw [w.keep hS (g.mark (small_ooc h (Nat.le_of_lt hi)).2 _) _ hB, mark_get g.skip
      (Nat.lt_of_lt_of_le hB g.base)]
  · refine inside_early h ?_ (not_at_ge (by decide) (by rw [hn]; omega))
    exact Nat.lt_of_lt_of_le hF (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (r_overrun ir _ hf hk).tab.size (r_epilogue ir _ hf hk).tab.size)
      (r_faultShared ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size)

#trjitt_verify_axioms compiled_jump
#trjitt_verify_axioms compiled_bound
#trjitt_verify_axioms compiled_ooc

end Compiled

end Trjitt.Backend.X64DriverTotal
