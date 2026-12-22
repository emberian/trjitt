import Trjitt.Backend.X64ColdSliceLayout

/-!
# The cold replay of a slice, on compiled code

A guarded slice whose window check failed leaves the hot code for the code `deoptNext` wrote for it. `slice_replay`: from the
label the guards branch to, the host runs the slice's words on the shared stepper, runs the terminal branch of a pubkey
comparison natively, repairs the vector registers the plan forwards through, and stands at the slice's rejoin label. If the
guest halts at one of the words, the host is back in the C caller with its exit code, pc and meter.
-/

namespace Trjitt.Backend.X64ColdSlice

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract HostLayout)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_mov32ri emitItems_append)
open Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.X64CondBranch (TargetOk)
open Trjitt.Backend.X64OpSimLatch (jcc_emitX64Op)
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64ColdMacro

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The guest over the words -/

theorem known_moved {p : PackedIrProg} (sys : SyscallHandler) (hw : PackedIrWf p) (hop : OperandWf p) {pc stride : Nat} {tok : Token}
    (lt : pc < p.numSlots) (hk : KnownAt p pc) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok))
    {s : PackedIrState} (hpc : s.vm.pc = pc) (hc : s.coldMidBlock = false) : Moved pc stride s (stepToken p sys tok s false) := by
  rcases hk with hk | ⟨toks, hM⟩
  case inr =>
    obtain ⟨rfl, rest, rfl⟩ := macro_head hM dec
    subst hpc
    exact hM.moves _ List.mem_cons_self sys s hc
  by_cases hu : unitSlot (p.getSlot pc) = true
  · exact slot_moved sys hop lt hu dec hpc hc
  · obtain ⟨i, hi, he, hst⟩ := pubkey_tok hw hop lt hk hu dec
    subst hpc
    by_cases hz : s.vm.cu ≤ 0
    · unfold stepToken; rw [ite_eq_left hz]; exact moved_halt
    rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ (hi.fits he) he, hst]
    exact insn_moved p sys he hz

/-- The run ends at the end of its range. -/
theorem run_pc {p : PackedIrProg} (sys : SyscallHandler) (hw : PackedIrWf p) (hop : OperandWf p) {last pc : Nat} {toks : List Token}
    (hr : RunOver p last pc toks) (hk : ∀ q, pc ≤ q → q < last → KnownAt p q) : ∀ {st st' : PackedIrState},
    st.vm.pc = pc → st.coldMidBlock = false → runToks p sys toks st = .cont st' → st'.vm.pc = last := by
  induction hr with
  | stop => intro st st' h _ hs; cases hs; exact h
  | @next pc stride tok rest lt hlt dec tail ih =>
    intro st st' h hc hs
    have hm := known_moved sys hw hop lt (hk pc (Nat.le_refl _) hlt) dec h hc
    have hg := (known_tok hw hop lt (hk pc (Nat.le_refl _) hlt) dec).step sys st
    rw [runToks] at hs
    revert hm hg hs
    cases stepToken p sys tok st false with
    | cont st1 =>
      intro hs hm hg
      obtain ⟨-, g⟩ : _ ∧ Straightened st st1 := hg
      exact ih (fun q h1 h2 => hk q (by omega) h2) hm.2.1 g.cold hs
    | halt => intro hs; cases hs
    | contSpan => intro hs; cases hs
    | haltSpan => intro hs; cases hs

/-- A run over whole slots costs what the block pays for them. -/
theorem run_sum {p : PackedIrProg} {last : Nat} : ∀ (n : Nat) {pc : Nat} {toks : List Token}, toks.length ≤ n → RunOver p last pc toks →
    (∀ q, pc ≤ q → q < last → Whole p last q) → toks.length = blockCuSum p pc last := by
  intro n
  induction n with
  | zero =>
    intro pc toks hn hr _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    cases hr
    rw [blockCuSum]; simp
  | succ n ih =>
    intro pc toks hn hr hu
    cases hr with
    | stop => rw [blockCuSum]; simp
    | @next _ stride tok rest lt hlt dec tail =>
      rcases hu pc (Nat.le_refl _) hlt with h | ⟨E, hM, hin⟩
      · obtain ⟨hs, -⟩ := slot_word h dec
        rw [List.length_cons] at hn
        rw [blockCuSum_of_lt p hlt, ← hs, List.length_cons, ih (by omega) tail (fun q h1 h2 => hu q (by omega) h2), unit_cost h dec, Nat.add_comm]
      · obtain ⟨r, e, tl⟩ := run_split E hM.words hin (.next lt hlt dec tail)
        have hp := hM.pos
        rw [e, List.length_append] at hn ⊢
        rw [blockCuSum_of_lt p hlt, hM.stride, hM.cost, ih (by omega) tl (fun q h1 h2 => hu q (by omega) h2)]

/-! ## The three runs -/

section Runs
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}

/-- Between slots of the compiled image. -/
abbrev LiveC (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState) (n : Nat) (s : State) : Prop :=
  Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE (x64FrameBias ir plan.cfg) ret thunk k st n s

/-- Where a cursor of the emission lands. -/
abbrev offOf (ir : PackedIrProg) (plan : MachPlan) (s : EmitState) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 s.cb.bytes.size

/-- **At the rejoin label of a slice**: between slots with `n` units outstanding, the forwarded frame slots in their vector
    registers and the invalidated windows zero. -/
def Rejoined (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (st : PackedIrState) (n : Nat) (s : State) : Prop :=
  LiveC arch a ir plan vmE ret thunk (land ir plan d.rejoinTgt) st n s ∧
    ∃ v, ∀ y, X64XmmProofs.xmmLo s y = repaired ir.cfg st (hintOf ir plan d) v y

theorem oreach_step {s : State} {P : State → Prop}
    (h : ∀ ms : X64Arch.MachineState, ms.1 = s → ∃ k mt, StepN arch.machine k ms mt ∧ P mt.1) : X64Arch.OReach arch H s P := by
  intro g pos
  obtain ⟨k, mt, h1, h2⟩ := h (s, pos) rfl
  exact ⟨k, (mt, g), X64Arch.stepN_oracle_of_machine arch H g h1, h2, rfl⟩

/-- **The call of the stepper and back.** -/
theorem call_run (h : DriverFits ir plan) (X : Laid ir plan l1 d) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg)
    (hgap : ir.cfg.enableStackFrameGaps = false) (hir : PackedIrWf ir) (hop : OperandWf ir) (hwf : AbiWf a)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hok : coldTakes ir d.startPc.toNat (stopOf ir d) 0 = true)
    (hk : ∀ q, d.startPc.toNat ≤ q → q < stopOf ir d → KnownAt ir q)
    (hlen : ∀ toks, RunOver ir (stopOf ir d) d.startPc.toNat toks → toks.length ≤ (owed d).toNat) {st : PackedIrState} {s : State}
    (hpc : st.vm.pc = d.startPc.toNat) (hfund : ((owed d).toNat : Int) ≤ st.vm.cu.toInt)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) st (owed d).toNat s) :
    ∃ toks, RunOver ir (stopOf ir d) d.startPc.toNat toks ∧ (∀ t ∈ toks, ColdTok ir.version t) ∧
      X64Arch.OReach arch H s (fun s' => match runToks ir sys toks st with
        | .cont st' => LiveC arch a ir plan vmE ret thunk (offOf ir plan (callSt ir plan l1 d)) st' ((owed d).toNat - toks.length) s'
        | .halt code vm => HaltRel a code vm s'
        | _ => False) := by
  have c1 : (callSt ir plan l1 d).cb = emitItems (entrySt ir plan l1 d).cb (deoptSite (entrySt ir plan l1 d).coldRawPool.refs.size.toUInt32
    d.startPc (owed d) (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32) := (afterCall_facts ir (drvInp plan) d (entrySt ir plan l1 d)).1
  have c2 : (callSt ir plan l1 d).coldRawPool = _ := (afterCall_facts ir (drvInp plan) d (entrySt ir plan l1 d)).2
  obtain ⟨toks, hrun, hiss⟩ := run_of_success (p := ir) (last := stopOf ir d) (stopOf ir d - d.startPc.toNat + 1)
    (entrySt ir plan l1 d).coldRawPool d.startPc.toNat 0 (takes_any (entrySt ir plan l1 d).coldRawPool hok)
  have hiss : Issued (entrySt ir plan l1 d).coldRawPool toks (callSt ir plan l1 d).coldRawPool := by rw [c2]; exact hiss
  have htoks := run_toks hir hop hrun hk
  have hsmall := pool_small h
  have hdict : Dict (entrySt ir plan l1 d).coldRawPool := X.front.dict (by
    have h1 := X.back.words.1
    have h2 : (entrySt ir plan l1 d).coldRawPool.words.size ≤ (callSt ir plan l1 d).coldRawPool.words.size := by
      rw [c2]; exact (poolLe_appendRun (entrySt ir plan l1 d).coldRawPool ir d.startPc.toNat (stopOf ir d) 0).words.1
    omega) (dict_init _)
  have hstream := compiled_stream h hiss hdict X.back
  have hruns : hasRuns (sExtStore ir (drvInp plan)) = true := by
    have h1 := issued_refs hiss
    have h2 := X.back.refs.1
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
  have N := compiled_entries h hruns
  have hsite := items_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (wf_compiled h)
    (deoptSite (entrySt ir plan l1 d).coldRawPool.refs.size.toUInt32 d.startPc (owed d) (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32)
    (entrySt ir plan l1 d).cb X.entry.wf (by rw [← c1]; exact X.call.ext) (fun opc t hm => by
      suffices ht : t.toNat < (compileX64CodeBuf ir plan).2.size from ⟨ht, (compiled_valid h _ ht).1⟩
      unfold deoptSite argItems at hm
      split at hm <;>
        simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false, Item.rel.injEq] at hm <;>
        rw [hm.2]
      · exact fixed_lt h (by decide)
      · exact fixed_lt h (by decide))
  obtain ⟨hat, hend⟩ := hsite
  have hend' : offOf ir plan (callSt ir plan l1 d) = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (entrySt ir plan l1 d).cb.bytes.size + itemsLen (deoptSite (entrySt ir plan l1 d).coldRawPool.refs.size.toUInt32
        d.startPc (owed d) (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32) := by unfold offOf; rw [c1]; exact hend
  have e17 : land ir plan (ir.numSlots + 17).toUInt32 = finalAt ir plan (ir.numSlots + 17) := land_fixed h (by decide)
  rw [X.label] at hL
  rw [hcfg] at I
  refine ⟨toks, hrun, htoks, ?_⟩
  unfold LiveC at hL ⊢
  rw [hcfg] at hL ⊢
  rw [hend']
  exact deopt_run I N hwf himg hL hat (by rw [← hend']; exact X.call.ins) hpc rfl rfl (by rw [e17]; exact hstream) htoks (hlen _ hrun) hfund

theorem _root_.Trjitt.Backend.X64ColdSlice.Laid.stopTargets (X : Laid ir plan l1 d) : (stopSt ir plan l1 d).targets = drvTargets ir (drvInp plan) := by
  have w : Walk 0 (callSt ir plan l1 d) (stopSt ir plan l1 d) := by
    show Walk 0 _ (afterStop _ _ _ _)
    unfold afterStop; infer_instance
  rw [w.targets, X.targets]

/-- **The repair and the jump back**, behind the replay's code `x`. -/
theorem repair_run (h : DriverFits ir plan) {x : EmitState} (hT : x.targets = drvTargets ir (drvInp plan)) (cx : Cur ir plan x.cb)
    (cr : Cur ir plan (repairReplay x (hintOf ir plan d)).cb)
    (cj : X64Ext (emitJmpRelaxFixup (repairReplay x (hintOf ir plan d)).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1)
    (hj : d.rejoinTgt.toNat < (compileX64CodeBuf ir plan).2.size ∧ land ir plan d.rejoinTgt < (compileX64 ir plan).code.size)
    (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    {F n : Nat} {st : PackedIrState} {s : State} (hF : (hintOf ir plan d).repair ≠ [] → FramePos F st)
    (hfit : ∀ f ∈ (hintOf ir plan d).repair, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true)
    (hL : LiveC arch a ir plan vmE ret thunk (offOf ir plan x) st n s) :
    X64Arch.OReach arch H s (Rejoined arch a ir plan vmE ret thunk d st n) := by
  obtain ⟨h1, h2, HL, hI⟩ := hL
  refine oreach_step fun ms hms => ?_
  subst hms
  have hsz := h.bytes
  have eimg : (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1 =
      (compileX64 ir plan).code := (compileX64_code ir plan).symm
  obtain ⟨k1, m1, r1, H1, W⟩ := sim_repairReplay (F := F) (cb := (compileX64CodeBuf ir plan).1) (offs := (compileX64CodeBuf ir plan).2)
    (ptid := (mkFixedTargets ir.numSlots).pcTable) x (hintOf ir plan d) (by rw [hT]; rfl) hgap hF
    (x64FrameBias_bound _ _) hfit ⟨hI, h1, by rw [eimg]; exact h2⟩ cx.wf (wf_compiled h) cr.ext
  obtain ⟨j1, j2⟩ := hj
  obtain ⟨m2, r2, I2, B2, A2, g2, e2, v2⟩ := sim_jmpRelax H1 cr.wf (wf_compiled h) hsz cj j1 (compiled_valid h _ j1)
    (by rw [eimg]; exact j2)
  rw [eimg] at A2
  exact ⟨_, m2, r1.trans r2, ⟨B2, A2, HL, I2⟩, X64XmmProofs.xmmLo ms.1, fun y => by
    rw [← W.xmm y]; unfold X64XmmProofs.xmmLo; rw [v2]⟩

/-- **The terminal branch of a pubkey comparison**, run natively behind the stepper. -/
theorem stop_run (h : DriverFits ir plan) (X : Laid ir plan l1 d) (hgap : ir.cfg.enableStackFrameGaps = false) (hsw : StartsWf ir (drvInp plan))
    {fast : Bool} {F : Nat} {off : Int16} (hj : JccOp (ir.getSlot (stopOf ir d)) off) (hstop : stopOf ir d < d.endPc.toNat)
    (hlt : stopOf ir d < ir.numSlots) (hb : d.blockMaxCu.toNat < 2 ^ 31)
    (hroom : d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat) < d.blockMaxCu.toNat) {st : PackedIrState} {s : State}
    (hpc : st.vm.pc = stopOf ir d) (hcold : st.coldMidBlock = false) (hF : fast = true → FramePos F st)
    (hfund : ((d.blockMaxCu.toNat - (d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat)) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hL : LiveC arch a ir plan vmE ret thunk (offOf ir plan (callSt ir plan l1 d)) st
      (d.blockMaxCu.toNat - (d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat))) s) :
    X64Arch.OReach arch H s (fun s' => ∃ st2, stepPackedIr ir sys st = .cont st2 ∧ (fast = true → FramePos F st2) ∧
      (LiveC arch a ir plan vmE ret thunk (offOf ir plan (stopSt ir plan l1 d)) st2
          (d.blockMaxCu.toNat - (d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat)) - 1) s' ∨
        LiveC arch a ir plan vmE ret thunk (finalAt ir plan (jumpId ir (jumpTargetPc (stopOf ir d) off))) st2 0 s')) := by
  obtain ⟨h1, h2, HL, hI⟩ := hL
  intro g pos
  have eimg : (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1 =
      (compileX64 ir plan).code := (compileX64_code ir plan).symm
  have eS : stopSt ir plan l1 d = emitX64Op ir (drvInp plan).info (callSt ir plan l1 d) (stopOf ir d) (ir.getSlot (stopOf ir d))
      d.blockMaxCu.toNat (d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat)) false false true := ite_eq_left hstop
  have xs := X.stop.ext
  have is := X.stop.ins
  rw [eS] at xs is
  unfold offOf
  rw [eS]
  generalize hcuB : d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat) = cuB at *
  generalize hbm : d.blockMaxCu.toNat = bmax at *
  generalize hop : ir.getSlot (stopOf ir d) = op at *
  generalize stopOf ir d = sp at *
  subst hpc
  have hn : bmax - cuB = bmax - min bmax (cuB + 1) + 1 := by omega
  obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hj.any st.vm
  have hsk : (callSt ir plan l1 d).targets.skip = 0 := by rw [X.targets]; rfl
  have hT : TargetOk (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (resolveJumpTarget (callSt ir plan l1 d).targets (jumpTargetPc st.vm.pc off))
      (boundOffset (callSt ir plan l1 d) (resolveJumpTarget (callSt ir plan l1 d).targets (jumpTargetPc st.vm.pc off))) := by
    have e := jumpId_eq h X.targets (jumpTargetPc st.vm.pc off)
    obtain ⟨j1, j2, j3⟩ := compiled_jump h (jumpTargetPc st.vm.pc off)
    refine ⟨by rw [e]; exact j1, by rw [e]; exact j2, fun start hs => ?_, by rw [e]; exact j3⟩
    rw [boundOffset_get _ _ hsk, e] at hs ⊢
    exact X.bound _ ((shortBackEdge_range _ _).mp hs).1
  have h1' := h1
  rw [hn] at h1'
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
  have H1 := jcc_emitX64Op arch a.codeBase (sys := sys) (ms := ((s, pos) : X64Arch.MachineState)) (plan := (drvInp plan).info) (w0 := false) (w1 := false)
    (slow := true) (ptid := (mkFixedTargets ir.numSlots).pcTable) hany hcu hlt hcold hop (X64RunSlots.srcOk_of hI hrho) (by omega) h1'
    X.call.wf (wf_compiled h) h.bytes xs hT is (by rw [eimg]; exact h2)
  have H2 := X64OpSim.SlotStep.toSpan (H1.weaken fun _ _ _ _ q => q.quiet)
  have C : Cursor ir.version ir.cfg arch.profile.feat (oracleEnv a) (a.site vmE (x64FrameBias ir plan.cfg) ret thunk) (entryTop a) fast F
      (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1
      (offOf ir plan (callSt ir plan l1 d)) (bmax - cuB) st.vm.pc st s := ⟨rfl, hcold, hfund, h1, by rw [eimg]; exact h2, ⟨HL, hI⟩, hF⟩
  have e := jumpId_eq h X.targets (jumpTargetPc st.vm.pc off)
  rw [hn] at C
  cases tkn with
  | true =>
    obtain ⟨st2, mt, k, r1, r2, r3, -⟩ := cursor_of_span (H := H) (g := g) (by simp only [↓reduceIte]; omega) C H2
    refine ⟨k, (mt, g), r2, ⟨st2, ?_, r3.inv.frame, .inr ?_⟩, rfl⟩
    · rcases r1 with ⟨r1, -⟩ | ⟨_, _, hc⟩
      · exact r1
      · omega
    · have r4 := r3.at_
      simp only [↓reduceIte] at r4
      rw [eimg] at r4
      exact ⟨r3.rel, by unfold finalAt; rw [← e]; exact r4, r3.inv.mem⟩
  | false =>
    obtain ⟨st2, mt, k, r1, r2, r3, -⟩ := cursor_of_span (H := H) (g := g) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) C H2
    refine ⟨k, (mt, g), r2, ⟨st2, ?_, r3.inv.frame, .inl ?_⟩, rfl⟩
    · rcases r1 with ⟨r1, -⟩ | ⟨_, _, hc⟩
      · exact r1
      · omega
    · have r4 := r3.at_
      have r5 := r3.rel
      simp only [Bool.false_eq_true, ↓reduceIte] at r4 r5
      rw [eimg] at r4
      rw [show bmax - cuB - 1 = bmax - min bmax (cuB + 1) by omega]
      exact ⟨r5, r4, r3.inv.mem⟩

/-! ## The whole replay -/

/-- Where the host stands when the guest has gone over the words to `st1`, with `n` units outstanding: at the rejoin label; or, behind a
    pubkey comparison's loads, its branch has run too, to the rejoin label or to the branch target. -/
def Back (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vmE : VmState)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (st1 : PackedIrState) (n : Nat) (s : State) : Prop :=
  if stopOf ir d < d.endPc.toNat then ∃ st2, stepPackedIr ir sys st1 = .cont st2 ∧
    (Rejoined arch a ir plan vmE ret thunk d st2 (n - 1) s ∨ ∃ off, JccOp (ir.getSlot (stopOf ir d)) off ∧
      LiveC arch a ir plan vmE ret thunk (finalAt ir plan (jumpId ir (jumpTargetPc (stopOf ir d) off))) st2 0 s)
  else Rejoined arch a ir plan vmE ret thunk d st1 n s

/-- What a task has to satisfy for its replay. All of it is a computation on the program and its plan. -/
structure Replays (ir : PackedIrProg) (plan : MachPlan) (F : Nat) (d : ColdDeoptTask) : Prop where
  ordinary : d.loopOoc = none
  takes    : coldTakes ir d.startPc.toNat (stopOf ir d) 0 = true
  known    : ∀ q, d.startPc.toNat ≤ q → q < stopOf ir d → KnownAt ir q
  before   : d.cuConsumedBefore.toNat ≤ d.blockMaxCu.toNat
  small    : d.blockMaxCu.toNat < 2 ^ 31
  /-- The words cost no more than the slice has debited. -/
  paid     : ∀ toks, RunOver ir (stopOf ir d) d.startPc.toNat toks → toks.length ≤ d.blockMaxCu.toNat - d.cuConsumedBefore.toNat
  /-- The slot behind the words, if there is one, is a branch the block has paid for, and every slot in front of it is one word. -/
  branch   : stopOf ir d < d.endPc.toNat → (∃ off, JccOp (ir.getSlot (stopOf ir d)) off) ∧ stopOf ir d < ir.numSlots ∧
    d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat) < d.blockMaxCu.toNat ∧
    ∀ toks, RunOver ir (stopOf ir d) d.startPc.toNat toks → toks.length = stopOf ir d - d.startPc.toNat
  slots    : ∀ f ∈ (hintOf ir plan d).repair, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true

/-- **The cold replay of a slice.** The host stands at the label the slice's guards branch to, with the slice's share of the block
    debit outstanding and funded. The host follows the guest over the slice's words: to the rejoin label, or to a halt that it
    reports to the C caller. A store's copy-on-write callback may run on the way. -/
theorem slice_replay (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d) {st : PackedIrState} {s : State}
    (hpc : st.vm.pc = d.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((d.blockMaxCu.toNat - d.cuConsumedBefore.toNat : Nat) : Int) ≤ st.vm.cu.toInt)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ toks st1, RunOver ir (stopOf ir d) d.startPc.toNat toks →
      runToks ir sys toks st = .cont st1 → FramePos F st1)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) st (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s) :
    ∃ toks, RunOver ir (stopOf ir d) d.startPc.toNat toks ∧ (∀ t ∈ toks, ColdTok ir.version t) ∧
      X64Arch.OReach arch H s (fun s' => match runToks ir sys toks st with
        | .cont st1 => Back arch a ir plan sys vmE ret thunk d st1 (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length) s'
        | .halt code vm => HaltRel a code vm s'
        | _ => False) := by
  have X := task_laid h hsw hl R.ordinary R.takes
  have eo := owed_toNat R.before
  obtain ⟨toks, hrun, htoks, hreach⟩ := call_run h X hS hcfg hgap hir hop hwf himg R.takes R.known (fun t ht => by rw [eo]; exact R.paid t ht)
    hpc (by rw [eo]; exact hfund) (by rw [eo]; exact hL)
  refine ⟨toks, hrun, htoks, X64Arch.OReach.trans hreach fun s1 h1 => ?_⟩
  rw [eo] at h1
  revert h1
  cases hr : runToks ir sys toks st with
  | halt code vm => exact fun h1 => X64Arch.OReach.refl h1
  | contSpan => exact fun h1 => h1.elim
  | haltSpan => exact fun h1 => h1.elim
  | cont st1 =>
    intro h1
    dsimp only at h1 ⊢
    have ran := runToks_ran sys htoks hr
    have hpc1 := run_pc sys hir hop hrun R.known hpc hcold hr
    have hcu := ran.cu
    have hpaid := R.paid toks hrun
    by_cases hstop : stopOf ir d < d.endPc.toNat
    · obtain ⟨⟨off, hj⟩, hlt, hroom, hall⟩ := R.branch hstop
      have hlen := hall toks hrun
      have en : d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length =
          d.blockMaxCu.toNat - (d.cuConsumedBefore.toNat + (stopOf ir d - d.startPc.toNat)) := by omega
      rw [en] at h1 ⊢
      refine X64Arch.OReach.trans (stop_run h X hgap hsw (fast := decide ((hintOf ir plan d).repair ≠ [])) (F := F) hj hstop hlt R.small
        hroom hpc1 (ran.cold hcold) (fun hf => hF (of_decide_eq_true hf) toks st1 hrun hr) (by omega) h1) fun s2 h2 => ?_
      obtain ⟨st2, g1, g2, g3⟩ := h2
      rcases g3 with g3 | g3
      · refine (repair_run h X.stopTargets X.stop X.repair X.jump X.rejoin hcfg hgap (F := F) (fun hf => g2 (decide_eq_true hf)) R.slots g3).mono fun s3 h3 => ?_
        unfold Back
        rw [ite_eq_left hstop]
        exact ⟨st2, g1, .inl h3⟩
      · refine X64Arch.OReach.refl ?_
        unfold Back
        rw [ite_eq_left hstop]
        exact ⟨st2, g1, .inr ⟨off, hj, g3⟩⟩
    · have eS : stopSt ir plan l1 d = callSt ir plan l1 d := ite_eq_right hstop
      refine (repair_run h X.stopTargets X.stop X.repair X.jump X.rejoin hcfg hgap (F := F) (fun hf => hF hf toks st1 hrun hr) R.slots (by rw [eS]; exact h1)).mono fun s3 h3 => ?_
      unfold Back
      rw [ite_eq_right hstop]
      exact h3

end Runs

#trjitt_verify_axioms call_run
#trjitt_verify_axioms repair_run
#trjitt_verify_axioms stop_run
#trjitt_verify_axioms slice_replay

end Trjitt.Backend.X64ColdSlice
