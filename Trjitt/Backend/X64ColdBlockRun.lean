import Trjitt.Backend.X64ColdCompiled
import Trjitt.Backend.X64ColdPath

/-!
# Underfunded blocks of a compiled program

`compiled_entries` places the two shared entries of the stepper. `cold_desc` is what the emitter writes for a block whose
words the pool took. `compiled_ooc_run` puts them together: from the descriptor of such a block, with the charge taken, the
guest's run over the block's words halts and the host is back in the C caller with its exit code, pc and meter.
-/

namespace Trjitt.Backend.X64ColdCompiled

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_alu64rr l_alu32rr l_mov32ri jmp_as_list unpack_items unpackItems
  emitItems_append desc_items descItems PureDesc sOoc_targets)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The entries -/

theorem l_push64 (b : CodeBuf) (r : X64Reg) : emitPush64 b r = emitX64List b (Trjitt.Emit.X64Encoder.push64 r) :=
  as_list (emitPush64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl) (by rcases b with ⟨_, _, _⟩; rfl)

theorem oocEntry_items (b : CodeBuf) (t : UInt32) : emitX64ColdOocEntry b t = emitItems b (oocEntryItems t) := by
  unfold emitX64ColdOocEntry
  dsimp only
  rw [l_alu64rr, l_alu32rr, l_push64, jmp_as_list]
  rfl

/-- The deopt entry: unpack and go on. -/
def deoptEntryItems (t : UInt32) : List Item := unpackItems ++ [.rel [0xE9#8] t]

theorem deoptEntry_items (b : CodeBuf) (t : UInt32) : emitX64ColdDeoptEntry b t = emitItems b (deoptEntryItems t) := by
  unfold deoptEntryItems
  rw [emitItems_append, ← unpack_items]
  exact jmp_as_list _ _

section

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The code between the two entries. -/
abbrev oocCode (ir : PackedIrProg) (plan : MachPlan) : CodeBuf :=
  emitItems (sExtStore ir (drvInp plan)).cb (unpackItems ++ oocEntryItems (ir.numSlots + 16).toUInt32)

theorem runEntry_state (hr : hasRuns (sExtStore ir (drvInp plan)) = true) :
    (sRunEntry ir (drvInp plan)).cb = emitItems (oocCode ir plan) (deoptEntryItems (ir.numSlots + 16).toUInt32) ∧
    ((sExtStore ir (drvInp plan)).targets.skip = 0 → (sRunEntry ir (drvInp plan)).targetOffs =
      (unpackColdArgs (sExtStore ir (drvInp plan)) (ir.numSlots + 12).toUInt32 (ir.numSlots + 13).toUInt32).targetOffs.set!
        (ir.numSlots + 14).toUInt32.toNat (oocCode ir plan).bytes.size.toUInt32) := by
  have e : sRunEntry ir (drvInp plan) = ((((unpackColdArgs (sExtStore ir (drvInp plan)) (ir.numSlots + 12).toUInt32
      (ir.numSlots + 13).toUInt32).withCb fun b => emitX64ColdOocEntry b (ir.numSlots + 16).toUInt32).markTargetHere
        (ir.numSlots + 14).toUInt32).withCb fun b => emitX64ColdDeoptEntry b (ir.numSlots + 16).toUInt32) := by
    unfold sRunEntry runEntryPhase
    exact ite_eq_left hr
  have ec : ((unpackColdArgs (sExtStore ir (drvInp plan)) (ir.numSlots + 12).toUInt32 (ir.numSlots + 13).toUInt32).withCb
      fun b => emitX64ColdOocEntry b (ir.numSlots + 16).toUInt32).cb = oocCode ir plan := by
    rw [withCb_cb, unpack_cb, oocEntry_items, unpack_items, ← emitItems_append]
  refine ⟨by rw [e, withCb_cb, markTargetHere_cb, ec, deoptEntry_items], fun hs => ?_⟩
  have hsk : ((unpackColdArgs (sExtStore ir (drvInp plan)) (ir.numSlots + 12).toUInt32 (ir.numSlots + 13).toUInt32).withCb
      fun b => emitX64ColdOocEntry b (ir.numSlots + 16).toUInt32).targets.skip = 0 := by
    rw [withCb_tasks]
    unfold unpackColdArgs
    dsimp only
    rw [markTargetHere_targets, withCb_tasks, markTargetHere_targets]; exact hs
  rw [e, withCb_tasks, mark_offs _ _ hsk, ec, withCb_tasks]

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

/-- **The entries of a compiled program with cold runs.** -/
theorem compiled_entries (hr : hasRuns (sExtStore ir (drvInp plan)) = true) :
    EntriesAt (compileX64 ir plan).code (land ir plan) (ir.numSlots + 12).toUInt32 (ir.numSlots + 13).toUInt32
      (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32 := by
  obtain ⟨hcb, hoffs⟩ := runEntry_state hr
  have hst := st_extStore h
  have T := t_runEntry ir (drvInp plan) hf hk h.small
  have hR := (r_runEntry ir (drvInp plan) hf hk).tab.cb
  have hS := small_of_reach T.reach h.small
  have hbase := hst.base
  have hoff := hoffs hst.skip
  have n12 := fixed_toNat ir (drvInp plan) hf (k := 12) (by decide)
  have n13 := fixed_toNat ir (drvInp plan) hf (k := 13) (by decide)
  have n14 := fixed_toNat ir (drvInp plan) hf (k := 14) (by decide)
  have hlt : ∀ k, k < 20 → ir.numSlots + k < (sExtStore ir (drvInp plan)).targetOffs.size := fun k hk' => by
    unfold fixedIds at hbase; omega
  have B := unpack_bind (s := sExtStore ir (drvInp plan)) (short := (ir.numSlots + 12).toUInt32)
    (wide := (ir.numSlots + 13).toUInt32) hst.skip (by omega) (by rw [n12]; exact hlt 12 (by decide)) (by rw [n13]; exact hlt 13 (by decide))
  obtain ⟨b0, b1, b2⟩ := B
  have hsz : (sRunEntry ir (drvInp plan)).targetOffs.size = (sExtStore ir (drvInp plan)).targetOffs.size := by
    rw [hoff, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, b0]
  -- the three cursors
  have g1 : Grew (sExtStore ir (drvInp plan)).cb (unpackCode (sExtStore ir (drvInp plan)).cb) := inferInstance
  have g2 : Grew (unpackCode (sExtStore ir (drvInp plan)).cb) (oocCode ir plan) := by
    show Grew _ (emitItems _ _)
    rw [emitItems_append, ← unpack_items]; exact grew_emitItems _ _
  have g3 : Grew (oocCode ir plan) (sRunEntry ir (drvInp plan)).cb := by rw [hcb]; exact grew_emitItems _ _
  have hlate : Grew (sRunEntry ir (drvInp plan)).cb (sFaultTable ir (drvInp plan)).cb :=
    ((r_midEntry ir _ hf hk).tab.cb.trans (r_core ir _ hf hk h.small).tab.cb).trans (r_faultTable ir _ hf hk).tab.cb
  have w2 := (g2.ext (Nat.lt_of_le_of_lt g3.le hS.2) (g1.ext (Nat.lt_of_le_of_lt (g2.trans g3).le hS.2) hst.tab.wf).2).2
  have w1 := (g1.ext (Nat.lt_of_le_of_lt (g2.trans g3).le hS.2) hst.tab.wf).2
  have mk : ∀ {k : Nat} {b : CodeBuf}, k < 20 → k ∉ [19, 16, 4, 17, 7] → CodeBufFixupsWf b → Grew b (sRunEntry ir (drvInp plan)).cb →
      (sRunEntry ir (drvInp plan)).targetOffs[ir.numSlots + k]! = b.bytes.size.toUInt32 →
      LabelAt ir plan (ir.numSlots + k) b (sRunEntry ir (drvInp plan)).cb := fun hk' hn hw hg hb => by
    have hl := hlt _ hk'
    refine label_mk h hw hg T.reach.tab.cb (Nat.lt_of_lt_of_le (by omega) T.reach.tab.size) ?_ (Or.inl (Nat.le_add_right _ _))
      fun e => by rw [e]; exact inside_late h hw (hg.trans hlate)
    rw [tail_keep T (by omega) (not_at_ne hn), hb]
  have L12 := mk (k := 12) (by decide) (by decide) hst.tab.wf hR (by
    rw [hoff, set!_get!_ne _ (by omega)]; rw [n12] at b1; exact b1)
  have L13 := mk (k := 13) (by decide) (by decide) w1 (g2.trans g3) (by
    rw [hoff, set!_get!_ne _ (by omega)]; rw [n13] at b2; exact b2)
  have L14 := mk (k := 14) (by decide) (by decide) w2 g3 (by
    rw [hoff, n14, set!_get!_eq _ (by rw [b0]; exact hlt 14 (by decide))])
  have hcore : (ir.numSlots + 16).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size := fixed_lt h (by decide)
  have hrel : ∀ opc t, Item.rel opc t ∈ unpackItems ++ [Item.rel [0xE9#8] (ir.numSlots + 16).toUInt32] →
      t.toNat < (compileX64CodeBuf ir plan).2.size := fun opc t hm => by
    simp only [unpackItems, List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false,
      Item.rel.injEq] at hm
    rw [hm.2]; exact hcore
  have hrel' : ∀ opc t, Item.rel opc t ∈ unpackItems ++ oocEntryItems (ir.numSlots + 16).toUInt32 →
      t.toNat < (compileX64CodeBuf ir plan).2.size := fun opc t hm => by
    simp only [unpackItems, oocEntryItems, List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or,
      or_false, Item.rel.injEq] at hm
    rw [hm.2]; exact hcore
  have I12 := items_label h L12 ((unpackItems ++ oocEntryItems (ir.numSlots + 16).toUInt32) ++ deoptEntryItems (ir.numSlots + 16).toUInt32)
    (by rw [hcb, emitItems_append]) fun opc t hm => (List.mem_append.mp hm).elim (hrel' opc t) (hrel opc t)
  have I14 := items_label h L14 (deoptEntryItems (ir.numSlots + 16).toUInt32) hcb hrel
  have e : ∀ {k : Nat}, k < 20 → land ir plan (ir.numSlots + k).toUInt32 = finalAt ir plan (ir.numSlots + k) := fun hk' => land_fixed h hk'
  have hwide := (items_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (wf_compiled h) unpackItems _ L12.wf
    (by rw [← unpack_items]; exact ext_compiled h w1 ((g2.trans g3).trans T.reach.tab.cb)) (fun opc t hm => by simp [unpackItems] at hm)).2
  refine ⟨by rw [e (by decide)]; exact (itemsAt_append.mp I12).1, ?_, by rw [e (by decide)]; exact I14,
    by rw [e (by decide)]; exact L12.inside, by rw [e (by decide)]; exact L13.inside, by rw [e (by decide)]; exact L14.inside⟩
  rw [e (by decide), e (by decide)]
  unfold finalAt
  rw [L12.offset, L13.offset, unpack_items]
  exact hwide

/-! ## A descriptor with a run -/

omit h in
theorem transfer_items (b : CodeBuf) (x pc cost short wide : UInt32) :
    emitColdTransfer (emitMov32ri b rax x) pc cost short wide = emitItems b (oocSite x pc cost short wide) := by
  have e : emitItems b (oocSite x pc cost short wide) =
      emitItems (emitX64List b (Trjitt.Emit.X64Encoder.mov32ri rax x)) (descItems pc cost short wide) := by
    unfold oocSite argItems descItems
    split <;> rfl
  rw [desc_items, l_mov32ri, e]

/-- The pool in front of descriptor `j`. -/
abbrev descPool (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : ColdPool := (sOoc ir (drvInp plan) j).coldRawPool

/-- The block's run and whether the pool took it. -/
abbrev descRun (ir : PackedIrProg) (plan : MachPlan) (j : Nat) : ColdPool × Bool :=
  (descPool ir plan j).appendRun ir plan.coldOocDescs[j]!.startPc.toNat plan.coldOocDescs[j]!.endPc.toNat
    plan.coldOocDescs[j]!.blockMaxCu.toNat

omit h in
/-- **What the emitter writes for a block whose words the pool took.** -/
theorem cold_desc {j : Nat} (hnp : ¬ PureDesc ir plan.coldOocDescs[j]!) (hr : X64ColdMacro.replays ir plan.coldOocDescs[j]!.startPc.toNat plan.coldOocDescs[j]!.endPc.toNat = true) (hok : (descRun ir plan j).2 = true) :
    (sOoc ir (drvInp plan) (j + 1)).cb = emitItems (sOoc ir (drvInp plan) j).cb
      (oocSite (descPool ir plan j).refs.size.toUInt32 plan.coldOocDescs[j]!.startPc plan.coldOocDescs[j]!.blockMaxCu
        (ir.numSlots + 12).toUInt32 (ir.numSlots + 13).toUInt32) ∧
      descPool ir plan (j + 1) = (descRun ir plan j).1 := by
  have hT := sOoc_targets ir (drvInp plan) j
  have hb : ¬ ((decide (plan.coldOocDescs[j]!.blockMaxCu.toNat ≤ 1) || isPureFixedSlotOocBlock ir plan.coldOocDescs[j]!.startPc.toNat
      plan.coldOocDescs[j]!.endPc.toNat) = true) := fun hx => hnp (by
    rcases Bool.or_eq_true _ _ ▸ hx with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr h1)
  have hm1 := markTargetHere_cb (sOoc ir (drvInp plan) j) (oocId ir (drvInp plan) j)
  have hm2 := pool_mark (sOoc ir (drvInp plan) j) (oocId ir (drvInp plan) j)
  have e : sOoc ir (drvInp plan) (j + 1) = emitX64ColdOocDesc ir (drvInp plan).info (sOoc ir (drvInp plan) j)
      plan.coldOocDescs[j]! (oocId ir (drvInp plan) j) := rfl
  have hok' : ((sOoc ir (drvInp plan) j).coldRawPool.appendRun ir plan.coldOocDescs[j]!.startPc.toNat plan.coldOocDescs[j]!.endPc.toNat
      plan.coldOocDescs[j]!.blockMaxCu.toNat).2 = true := hok
  show _ = emitItems _ (oocSite (sOoc ir (drvInp plan) j).coldRawPool.refs.size.toUInt32 _ _ _ _) ∧
    (sOoc ir (drvInp plan) (j + 1)).coldRawPool = ((sOoc ir (drvInp plan) j).coldRawPool.appendRun ir plan.coldOocDescs[j]!.startPc.toNat plan.coldOocDescs[j]!.endPc.toNat
      plan.coldOocDescs[j]!.blockMaxCu.toNat).1
  clear hok
  rw [e]
  unfold emitX64ColdOocDesc
  dsimp only
  rw [ite_eq_right hb, hT]
  revert hm1 hm2 hok'
  generalize (sOoc ir (drvInp plan) j).markTargetHere (oocId ir (drvInp plan) j) = m
  generalize sOoc ir (drvInp plan) j = s0
  intro hm1 hm2 hok
  rcases m with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, cb⟩
  dsimp only at hm1 hm2
  subst hm1 hm2
  simp only [EmitState.appendColdRun, hr, EmitState.offerColdRun, appendAt_eq, hok, ↓reduceIte]
  exact ⟨transfer_items _ _ _ _ _ _, rfl⟩

omit h in
/-- A run leaves references. -/
theorem issued_refs {p q : ColdPool} {toks : List Token} (hi : Issued p toks q) : p.refs.size < q.refs.size := by
  have push : ∀ (p : ColdPool) (i : UInt32), p.refs.size < (p.pushRef i).refs.size := fun p i => by
    obtain ⟨_, refs, _, _⟩ := p
    show refs.size < (ColdPool.pushIndex refs i).size
    rw [pushIndex_eq, CodeBuf.pushBytes_size]
    unfold refBytes
    split <;> simp
  induction hi with
  | stop p => exact push p 0
  | @next p q toks w lit _ ih =>
    have := (poolLe_intern p w lit).refs.1
    have := push (p.intern w lit).1 (p.intern w lit).2
    omega

omit h in
/-- The words of a run are words the stepper knows. -/
theorem path_toks (hw : PackedIrWf ir) (hop : OperandWf ir) {last pc : Nat} {toks : List Token} (hl : ColdPath ir last pc toks)
    (hs : ∀ q, pc ≤ q → q < last → X64ColdMacro.ColdSlot ir q) : ∀ t ∈ toks, ColdTok ir.version t := by
  induction hl with
  | stop => intro t ht; cases ht
  | next lt hlt dec _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact X64ColdMacro.cold_tok hop lt (hs _ (Nat.le_refl _) hlt) dec
    · exact ih (fun q h1 h2 => hs q (by omega) h2) t ht

/-- **An underfunded block of a compiled program.** The host stands at the descriptor of a block that the pool took, with the block's charge taken, in the state every slot leaves. The guest's run over the block's words halts, and
    the host returns to the C caller with that exit code, pc and meter. A store's copy-on-write callback may run on the way. -/
theorem compiled_ooc_run {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg)
    (hgap : ir.cfg.enableStackFrameGaps = false) (hir : PackedIrWf ir) (hop : OperandWf ir) (hwf : AbiWf a)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {vmE : VmState} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
    {j : Nat} (hj : j < plan.coldOocDescs.size) (hnp : ¬ PureDesc ir plan.coldOocDescs[j]!) (hr : X64ColdMacro.replays ir plan.coldOocDescs[j]!.startPc.toNat plan.coldOocDescs[j]!.endPc.toNat = true) (hok : (descRun ir plan j).2 = true)
    (hunit : ∀ pc, plan.coldOocDescs[j]!.startPc.toNat ≤ pc → pc < plan.coldOocDescs[j]!.endPc.toNat → X64ColdMacro.ColdSlot ir pc)
    {st : PackedIrState} {s : State} (hpc : st.vm.pc = plan.coldOocDescs[j]!.startPc.toNat) 
    (hL : Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE (x64FrameBias ir plan.cfg) ret thunk
      (finalAt ir plan (oocId ir (drvInp plan) j).toNat) st plan.coldOocDescs[j]!.blockMaxCu.toNat s) :
    ∃ toks, ColdPath ir plan.coldOocDescs[j]!.endPc.toNat plan.coldOocDescs[j]!.startPc.toNat toks ∧ toks.length + 1 = plan.coldOocDescs[j]!.blockMaxCu.toNat ∧
      X64Arch.OReach arch H s (fun s' => ∃ code vm, replay ir sys toks st = .halt code vm ∧ HaltRel a code vm s') := by
  have hpos : 0 < plan.coldOocDescs[j]!.blockMaxCu.toNat := by
    rcases Nat.eq_zero_or_pos plan.coldOocDescs[j]!.blockMaxCu.toNat with h0 | h0
    · exact absurd (Or.inl (by omega)) hnp
    · exact h0
  obtain ⟨c1, c2⟩ := cold_desc hnp hr hok
  obtain ⟨toks, hlin, hlen, hiss⟩ := path_of_success hpos (plan.coldOocDescs[j]!.endPc.toNat - plan.coldOocDescs[j]!.startPc.toNat + 1)
    (descPool ir plan j) plan.coldOocDescs[j]!.startPc.toNat 0 hok
  have hiss' : Issued (descPool ir plan j) toks (descPool ir plan (j + 1)) := by rw [c2]; exact hiss
  have hle := pool_ooc (ir := ir) (plan := plan) (j := j + 1) hj
  have hle0 := pool_ooc (ir := ir) (plan := plan) (j := j) (Nat.le_of_lt hj)
  have hsmall := pool_small h
  have hdict : Dict (descPool ir plan j) := (pool_front (ir := ir) (plan := plan) j).dict (by have := hle0.words.1; omega) (dict_init _)
  have hstream := compiled_stream h hiss' hdict hle
  have hruns : hasRuns (sExtStore ir (drvInp plan)) = true := by
    have h1 := issued_refs hiss'
    have h2 : (descPool ir plan (j + 1)).refs.size ≤ (endPool ir plan).refs.size := hle.refs.1
    have h3 : (sExtStore ir (drvInp plan)).coldRawPool = endPool ir plan := by
      rw [show endPool ir plan = _ from (pool_tail ir (drvInp plan)).1, (pool_tail ir (drvInp plan)).2.2]
    unfold hasRuns
    rw [h3]
    unfold ByteArray.isEmpty
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    show (endPool ir plan).refs.size ≠ 0
    omega
  have hcore : HasCore ir plan := by unfold HasCore; rw [hruns]; rfl
  have I := compiled_coldImage h hcore hS (hcfg ▸ hgap) himg
  rw [hcfg] at I hL
  have N := compiled_entries h hruns
  have L := compiled_ooc h (i := j) hj
  have hsite := items_label h L _ c1 fun opc t hm => by
    unfold oocSite argItems at hm
    split at hm <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false, Item.rel.injEq] at hm <;>
      rw [hm.2]
    · exact fixed_lt h (by decide)
    · exact fixed_lt h (by decide)
  have e17 : land ir plan (ir.numSlots + 17).toUInt32 = finalAt ir plan (ir.numSlots + 17) := land_fixed h (by decide)
  exact ⟨toks, hlin, by omega, ooc_run I N hwf himg hL hsite hpc rfl rfl (by rw [e17]; exact hstream) (path_toks hir hop hlin hunit)⟩

#trjitt_verify_axioms compiled_ooc_run
#trjitt_verify_axioms compiled_entries

end

end Trjitt.Backend.X64ColdCompiled
