import Trjitt.Backend.X64ColdSliceReplay

/-!
# A replayed slice against the program's own steps

`slice_steps`: for a slice of instructions and whole macros, the replay of `slice_replay` in the steps of the optimized program: the
guest takes the slice's slots and the host stands at the rejoin label, or the guest halts in one of them and the host has reported
that halt.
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
open Trjitt.Backend.X64ProgramSim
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

/-! ## The guest -/

theorem runToks_append {p : PackedIrProg} (sys : SyscallHandler) : ∀ (E rest : List Token) (s : PackedIrState),
    runToks p sys (E ++ rest) s = match runToks p sys E s with
      | .cont s1 => runToks p sys rest s1
      | o => o
  | [], _, _ => rfl
  | e :: E, rest, s => by
    rw [List.cons_append, runToks, runToks]
    cases stepToken p sys e s false with
    | cont s1 => exact runToks_append sys E rest s1
    | _ => rfl

/-- What the words did, in the program's own steps. -/
def Over (ir : PackedIrProg) (sys : SyscallHandler) (last n : Nat) (t : PackedIrState) : PackedStepOutcome → Prop
  | .cont s1 => ∃ t1, GPath ir sys n t t1 ∧ s1.vm = t1.vm ∧ t1.coldMidBlock = false ∧ t1.vm.pc = last ∧
      (PackedIrStateValid t → PackedIrStateValid t1)
  | .halt code vm => ∃ vm', Fated ir sys code vm' t ∧ Alike code vm vm'
  | _ => False

/-- **The words of a slice are the slice.** -/
theorem over_of_run {ir : PackedIrProg} (sys : SyscallHandler) (hw : PackedIrWf ir) (hop : OperandWf ir)
    (hgap : ir.cfg.enableStackFrameGaps = false) {last : Nat} : ∀ (n : Nat) {pc : Nat} {toks : List Token}, toks.length ≤ n → RunOver ir last pc toks →
    (∀ q, pc ≤ q → q < last → Whole ir last q) → ∀ {s t : PackedIrState}, SameVm s t → t.vm.pc = pc → 11 ≤ t.vm.regs.size →
    PackedIrStateValid t → Cacheless ir t → Over ir sys last toks.length t (runToks ir sys toks s) := by
  intro n
  induction n with
  | zero =>
    intro pc toks hn hr _ s t h hpc _ _ _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    cases hr
    exact ⟨t, .refl t, h.1, h.2.2, hpc, id⟩
  | succ n ih =>
    intro pc toks hn hr hu s t hsm hpc hsz hv hca
    cases hr with
    | stop => exact ⟨t, .refl t, hsm.1, hsm.2.2, hpc, id⟩
    | @next _ stride tok rest lt hlt dec tail =>
      have hval := fun (t' : PackedIrState) => (stepPackedIr_preserves_valid ir sys (st' := t') hv).1
      rcases hu pc (Nat.le_refl _) hlt with hun | ⟨E, hM, hin⟩
      · have hsame := slot_same sys hop hgap lt hun dec hsm hpc fun _ => hv
        have hm := slot_moved sys hop lt hun dec (by rw [hsm.1]; exact hpc) hsm.2.1
        have hg := (known_tok hw hop lt (Whole.known (.inl hun : Whole ir last pc)) dec).step sys s
        rw [runToks]
        revert hsame hm hg
        cases stepToken ir sys tok s false with
        | cont s1 =>
          cases ht : stepPackedIr ir sys t with
          | cont t1 =>
            intro hs1 hm hg
            obtain ⟨-, g⟩ : _ ∧ Straightened s s1 := hg
            have T : Took ir sys 1 t t1 := .inl ⟨ht, rfl⟩
            have r := ih (by rw [List.length_cons] at hn; omega) tail (fun q h1 h2 => hu q (by omega) h2) hs1 (by rw [← hs1.1]; exact hm.2.1)
              (by rw [← hs1.1, g.size, hsm.1]; exact hsz) (hval t1 ht) (hca.took T)
            dsimp only
            revert r
            cases runToks ir sys rest s1 with
            | cont s2 =>
              rintro ⟨t2, g1, g2, g3, g4, g5⟩
              exact ⟨t2, .step T g1, g2, g3, g4, fun _ => g5 (hval t1 ht)⟩
            | halt code vm => rintro ⟨vm', f, a⟩; exact ⟨vm', .later T f, a⟩
            | contSpan => exact id
            | haltSpan => exact id
          | halt => intro hs1; exact hs1.elim
          | contSpan => intro hs1; exact hs1.elim
          | haltSpan => intro hs1; exact hs1.elim
        | halt c v =>
          cases ht : stepPackedIr ir sys t with
          | halt c' v' =>
            intro hs1 _ _
            obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
            exact ⟨_, .now (.now ht), .refl _ _⟩
          | cont => intro hs1; exact hs1.elim
          | contSpan => intro hs1; exact hs1.elim
          | haltSpan => intro hs1; exact hs1.elim
        | contSpan => intro _ hm; exact hm.elim
        | haltSpan => intro _ hm; exact hm.elim
      · have hpos := hM.pos
        have sem := hM.sem sys hsm hpc hsz hca
        obtain ⟨rest', e, tl⟩ := run_split E hM.words hin (.next lt hlt dec tail)
        rw [e, List.length_append] at hn ⊢
        rw [runToks_append]
        revert sem
        cases hq : runToks ir sys E s with
        | cont s1 =>
          rintro ⟨t1, T, hs1, hp1⟩
          have R := runToks_ran sys hM.valid hq
          have hv1 : PackedIrStateValid t1 := valid_took hv T
          have r := ih (by omega) tl (fun q h1 h2 => hu q (by omega) h2) hs1 (by rw [← hs1.1, hp1, hpc]) (by rw [← hs1.1, R.size, hsm.1]; exact hsz) hv1 (hca.took T)
          dsimp only
          revert r
          cases runToks ir sys rest' s1 with
          | cont s2 =>
            rintro ⟨t2, g1, g2, g3, g4, g5⟩
            exact ⟨t2, by rw [Nat.add_comm]; exact .step T g1, g2, g3, g4, fun _ => g5 hv1⟩
          | halt code vm => rintro ⟨vm', f, a⟩; exact ⟨vm', .later T f, a⟩
          | contSpan => exact id
          | haltSpan => exact id
        | halt c v => rintro ⟨vm', h1, h2⟩; exact ⟨vm', .now h1, h2⟩
        | contSpan => exact fun h => h.elim
        | haltSpan => exact fun h => h.elim

section Runs
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}

/-- The host's state is about the guest's registers and memory, not about its window cache. -/
theorem live_congr {k n : Nat} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : LiveC arch a ir plan vmE ret thunk k st n s) : LiveC arch a ir plan vmE ret thunk k t n s :=
  X64ColdSim.Live.congr e h

theorem rejoined_congr {n : Nat} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : Rejoined arch a ir plan vmE ret thunk d st n s) : Rejoined arch a ir plan vmE ret thunk d t n s := by
  obtain ⟨h1, v, h2⟩ := h
  refine ⟨live_congr e h1, v, fun y => ?_⟩
  rw [h2]
  have es : ∀ off, slotVal ir.cfg st off = slotVal ir.cfg t off := fun off => by unfold slotVal; rw [e]
  unfold repaired
  simp only [es]

/-- How a replay ends, for a guest that was at the slice's first slot in `t`. -/
def SliceEnd (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vmE : VmState)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (t : PackedIrState) (s : State) : Prop :=
  (∃ t1, GPath ir sys (blockCuSum ir d.startPc.toNat d.endPc.toNat) t t1 ∧ t1.vm.pc = d.endPc.toNat ∧ t1.coldMidBlock = false ∧
    (PackedIrStateValid t → PackedIrStateValid t1) ∧ Rejoined arch a ir plan vmE ret thunk d t1
      (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - blockCuSum ir d.startPc.toNat d.endPc.toNat) s) ∨
  ∃ code vm vm', Fated ir sys code vm' t ∧ Alike code vm vm' ∧ HaltRel a code vm s

/-- **The cold replay of a slice, in the program's own steps.** -/
theorem slice_steps (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d) (he : stopOf ir d = d.endPc.toNat)
    (hu : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → Whole ir d.endPc.toNat q) {t : PackedIrState} {s : State}
    (hpc : t.vm.pc = d.startPc.toNat) (hcold : t.coldMidBlock = false) (hv : PackedIrStateValid t) (hca : Cacheless ir t)
    (hfund : ((d.blockMaxCu.toNat - d.cuConsumedBefore.toNat : Nat) : Int) ≤ t.vm.cu.toInt)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ t1, GPath ir sys (blockCuSum ir d.startPc.toNat d.endPc.toNat) t t1 → t1.vm.pc = d.endPc.toNat →
      FramePos F t1)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s) :
    X64Arch.OReach arch H s (SliceEnd arch a ir plan sys vmE ret thunk d t) := by
  have hov := fun toks (hr : RunOver ir (stopOf ir d) d.startPc.toNat toks) =>
    over_of_run sys hir hop hgap _ (Nat.le_refl _) hr (by rw [he]; exact hu) (s := t) ⟨rfl, hcold, hcold⟩ hpc hL.1.1.2.1 hv hca
  obtain ⟨toks, hrun, htoks, hr⟩ := slice_replay h hS hcfg hgap hir hop hsw hwf himg hl R hpc hcold hfund (fun hf toks st1 h1 h2 => by
    have o := hov toks h1
    rw [h2] at o
    obtain ⟨t1, g1, g2, -, g4, -⟩ := o
    have e1 := run_sum _ (Nat.le_refl _) h1 (by rw [he]; exact hu)
    rw [he] at e1
    rw [e1] at g1
    have P := hF hf t1 g1 (by rw [g4, he])
    exact ⟨by rw [g2]; exact P.writable, by rw [g2]; exact P.lo, by rw [g2]; exact P.hi⟩) hL
  have o := hov toks hrun
  have hlen := run_sum _ (Nat.le_refl _) hrun (by rw [he]; exact hu)
  rw [he] at hlen
  refine hr.mono fun s1 h1 => ?_
  revert h1 o
  cases runToks ir sys toks t with
  | cont st1 =>
    rintro ⟨t1, g1, g2, g3, g4, g5⟩ h1
    replace h1 : Rejoined arch a ir plan vmE ret thunk d st1 (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length) s1 := by
      have hb : Back arch a ir plan sys vmE ret thunk d st1 (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length) s1 := h1
      unfold Back at hb
      rwa [ite_eq_right (by rw [he]; exact Nat.lt_irrefl _)] at hb
    rw [hlen] at g1 h1
    exact .inl ⟨t1, g1, by rw [g4, he], g3, g5, rejoined_congr g2 h1⟩
  | halt code vm => exact fun ⟨vm', o, al⟩ h1 => .inr ⟨code, vm, vm', o, al, h1⟩
  | contSpan => exact fun _ h1 => h1.elim
  | haltSpan => exact fun _ h1 => h1.elim

#trjitt_verify_axioms over_of_run
#trjitt_verify_axioms slice_steps

end Runs

end Trjitt.Backend.X64ColdSlice
