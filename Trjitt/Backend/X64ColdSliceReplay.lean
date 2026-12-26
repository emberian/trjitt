import Trjitt.Backend.X64ColdSliceLayout

/-!
# The cold replay of a slice, on compiled code

A guarded slice whose window check failed leaves the hot code for the code `deoptNext` wrote for it. `slice_replay`: from the
label the guards branch to, the host runs the slice's words on the shared stepper, repairs the vector registers the plan forwards
through, and stands at the slice's rejoin label. If the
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
open Trjitt.Backend.X64ColdOoc (as_list l_mov32ri emitItems_append)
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

theorem known_moved {p : PackedIrProg} (sys : SyscallHandler) (hop : OperandWf p) {pc stride : Nat} {tok : Token}
    (lt : pc < p.numSlots) (hk : KnownAt p pc) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok))
    {s : PackedIrState} (hpc : s.vm.pc = pc) (hc : s.coldMidBlock = false) : Moved pc stride s (stepToken p sys tok s false) := by
  rcases hk with hu | ⟨toks, hM⟩
  · exact slot_moved sys hop lt hu dec hpc hc
  · obtain ⟨rfl, rest, rfl⟩ := words_head hM.pos hM.words dec
    subst hpc
    exact hM.moves _ List.mem_cons_self sys s hc

/-- The run ends at the end of its range. -/
theorem run_pc {p : PackedIrProg} (sys : SyscallHandler) (hop : OperandWf p) {last pc : Nat} {toks : List Token}
    (hr : RunOver p last pc toks) (hk : ∀ q, pc ≤ q → q < last → KnownAt p q) : ∀ {st st' : PackedIrState},
    st.vm.pc = pc → st.coldMidBlock = false → runToks p sys toks st = .cont st' → st'.vm.pc = last := by
  induction hr with
  | stop => intro st st' h _ hs; cases hs; exact h
  | @next pc stride tok rest lt hlt dec tail ih =>
    intro st st' h hc hs
    have hm := known_moved sys hop lt (hk pc (Nat.le_refl _) hlt) dec h hc
    have hg := (known_tok hop lt (hk pc (Nat.le_refl _) hlt) dec).step sys st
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
    (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState) (n : Int) (s : State) : Prop :=
  Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE (x64FrameBias ir plan.cfg) ret thunk k st n s

/-- Where a cursor of the emission lands. -/
abbrev offOf (ir : PackedIrProg) (plan : MachPlan) (s : EmitState) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 s.cb.bytes.size

/-- **At the rejoin label of a slice**: between slots with `n` units outstanding, the forwarded frame slots in their vector
    registers and the invalidated windows zero. -/
def Rejoined (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (st : PackedIrState) (n : Int) (s : State) : Prop :=
  LiveC arch a ir plan vmE ret thunk (land ir plan d.rejoinTgt) st n s ∧
    ∃ v, ∀ y, X64XmmProofs.xmmLo s y = repaired ir.cfg st (hintOf ir plan d) v y

theorem oreach_step {s : State} {P : State → Prop}
    (h : ∀ ms : X64Arch.MachineState, ms.1 = s → ∃ k mt, StepN arch.machine k ms mt ∧ P mt.1) : X64Arch.OReach arch H s P := by
  intro g pos
  obtain ⟨k, mt, h1, h2⟩ := h (s, pos) rfl
  exact ⟨k, (mt, g), X64Arch.stepN_oracle_of_machine arch H g h1, h2, rfl⟩

/-- **The call of the stepper and back**, for a guest with `β` units more than the meter: a run that ends below 0 may be cut short. -/
theorem call_run (h : DriverFits ir plan) (X : Laid ir plan l1 d) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg)
    (hgap : ir.cfg.enableStackFrameGaps = false) (hir : PackedIrWf ir) (hop : OperandWf ir) (hwf : AbiWf a)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hok : runTakes ir d.startPc.toNat d.endPc.toNat 0 = true)
    (hk : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → KnownAt ir q)
    {st : PackedIrState} {s : State} {β : Int} (hsm : (owed d).natAbs < 2 ^ 31)
    (hpc : st.vm.pc = d.startPc.toNat) (hfund : ∀ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks → (toks.length : Int) ≤ st.vm.cu.toInt)
    (hrng : (∀ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks → -2 ^ 62 < st.vm.cu.toInt - toks.length - β) ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) st (owed d + β) s) :
    ∃ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks ∧ (∀ t ∈ toks, ColdTok ir.version t) ∧
      X64Arch.OReach arch H s (fun s' => (match runToks ir sys toks st with
        | .cont st' => LiveC arch a ir plan vmE ret thunk (offOf ir plan (callSt ir plan l1 d)) st' (owed d + β - toks.length) s'
        | .halt code vm => Told a β code vm s'
        | _ => False) ∨ Cut a ir sys β toks st s') := by
  have c1 : (callSt ir plan l1 d).cb = emitItems (entrySt ir plan l1 d).cb (deoptSite (entrySt ir plan l1 d).coldRawPool.refs.size.toUInt32
    d.startPc (owed d) (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32) := (afterCall_facts ir (drvInp plan) d (entrySt ir plan l1 d) (runTakes_yes hok).1).1
  have c2 : (callSt ir plan l1 d).coldRawPool = _ := (afterCall_facts ir (drvInp plan) d (entrySt ir plan l1 d) (runTakes_yes hok).1).2
  obtain ⟨toks, hrun, hiss⟩ := run_of_success (p := ir) (last := d.endPc.toNat) (d.endPc.toNat - d.startPc.toNat + 1)
    (entrySt ir plan l1 d).coldRawPool d.startPc.toNat 0 (takes_any (entrySt ir plan l1 d).coldRawPool (runTakes_yes hok).2)
  have hiss : Issued (entrySt ir plan l1 d).coldRawPool toks (callSt ir plan l1 d).coldRawPool := by rw [c2]; exact hiss
  have htoks := run_toks hir hop hrun hk
  have hsmall := pool_small h
  have hdict : Dict (entrySt ir plan l1 d).coldRawPool := X.front.dict (by
    have h1 := X.back.words.1
    have h2 : (entrySt ir plan l1 d).coldRawPool.words.size ≤ (callSt ir plan l1 d).coldRawPool.words.size := by
      rw [c2]; exact (poolLe_appendRun (entrySt ir plan l1 d).coldRawPool ir d.startPc.toNat d.endPc.toNat 0).words.1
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
  exact deopt_run I N hwf himg hsm hL hat (by rw [← hend']; exact X.call.ins) hpc rfl rfl (by rw [e17]; exact hstream) htoks (hfund _ hrun) ⟨hrng.1 _ hrun, hrng.2⟩

/-- **The repair and the jump back**, behind the replay's code `x`. -/
theorem repair_run (h : DriverFits ir plan) {x : EmitState} (hT : x.targets = drvTargets ir (drvInp plan)) (cx : Cur ir plan x.cb)
    (cr : Cur ir plan (repairReplay x (hintOf ir plan d)).cb)
    (cj : X64Ext (emitJmpRelaxFixup (repairReplay x (hintOf ir plan d)).cb d.rejoinTgt) (compileX64CodeBuf ir plan).1)
    (hj : d.rejoinTgt.toNat < (compileX64CodeBuf ir plan).2.size ∧ land ir plan d.rejoinTgt < (compileX64 ir plan).code.size)
    (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    {F : Nat} {n : Int} {st : PackedIrState} {s : State} (hF : (hintOf ir plan d).repair ≠ [] → FramePos F st)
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

/-! ## The whole replay -/

/-- What a task has to satisfy for its replay. All of it is a computation on the program and its plan. -/
structure Replays (ir : PackedIrProg) (plan : MachPlan) (F : Nat) (d : ColdDeoptTask) : Prop where
  linear   : linearDeoptEnd ir d.startPc.toNat d.endPc.toNat = d.endPc.toNat
  takes    : runTakes ir d.startPc.toNat d.endPc.toNat 0 = true
  known    : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → KnownAt ir q
  look     : d.look = none
  small    : (owed d).natAbs < 2 ^ 31
  slots    : ∀ f ∈ (hintOf ir plan d).repair, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true

/-- **The cold replay of a slice.** The host stands at the label the slice's guards branch to, with the debit in front of the slice
    outstanding and the slice funded, by `β` units that only `st` has if need be. The host follows the guest over the slice's words:
    to the rejoin label, or to a halt that it reports to the C caller. A store's copy-on-write callback may run on the way. -/
theorem slice_replay (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d) {st : PackedIrState} {s : State}
    (hpc : st.vm.pc = d.startPc.toNat) (hcold : st.coldMidBlock = false)
    {β : Int} (hfund : ∀ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks → (toks.length : Int) ≤ st.vm.cu.toInt)
    (hrng : (∀ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks → -2 ^ 62 < st.vm.cu.toInt - toks.length - β) ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ toks st1, RunOver ir d.endPc.toNat d.startPc.toNat toks →
      runToks ir sys toks st = .cont st1 → FramePos F st1)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) st (owed d + β) s) :
    ∃ toks, RunOver ir d.endPc.toNat d.startPc.toNat toks ∧ (∀ t ∈ toks, ColdTok ir.version t) ∧
      X64Arch.OReach arch H s (fun s' => (match runToks ir sys toks st with
        | .cont st1 => Rejoined arch a ir plan vmE ret thunk d st1 (owed d + β - toks.length) s'
        | .halt code vm => Told a β code vm s'
        | _ => False) ∨ Cut a ir sys β toks st s') := by
  have X := task_laid h hsw hl R.look R.linear R.takes
  obtain ⟨toks, hrun, htoks, hreach⟩ := call_run h X hS hcfg hgap hir hop hwf himg R.takes R.known R.small hpc hfund hrng hL
  refine ⟨toks, hrun, htoks, X64Arch.OReach.trans hreach fun s1 h1 => ?_⟩
  rcases h1 with h1 | h1
  rotate_left
  · exact X64Arch.OReach.refl (.inr h1)
  revert h1
  cases hr : runToks ir sys toks st with
  | halt code vm => exact fun h1 => X64Arch.OReach.refl (.inl h1)
  | contSpan => exact fun h1 => h1.elim
  | haltSpan => exact fun h1 => h1.elim
  | cont st1 =>
    intro h1
    dsimp only at h1 ⊢
    exact (repair_run h X.targets X.call X.repair X.jump X.rejoin hcfg hgap (F := F) (fun hf => hF hf toks st1 hrun hr) R.slots h1).mono
      fun _ h2 => .inl h2

end Runs

#trjitt_verify_axioms call_run
#trjitt_verify_axioms repair_run
#trjitt_verify_axioms slice_replay

end Trjitt.Backend.X64ColdSlice
