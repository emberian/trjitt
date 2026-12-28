import Trjitt.Backend.X64ColdSliceReplay
import Trjitt.Backend.X64CertRun
import Trjitt.Backend.X64ColdMidDispatch
import Trjitt.Backend.X64ShortRun

/-!
# A replayed slice against the program's own steps

`slice_steps`: for a slice of instructions and whole macros, the replay of `slice_replay` in the steps of the optimized program: the
guest takes the slice's slots and the host stands at the rejoin label, or the guest halts in one of them and the host has reported
that halt.
-/

namespace Trjitt.Backend.X64ColdSlice
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.X64CondBranch (TargetOk)
open Trjitt.Backend.X64OpSimLatch (jcc_emitX64Op)
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64ColdMacro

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

/-- What `n` words did, in the program's own steps. -/
def Over (ir : PackedIrProg) (sys : SyscallHandler) (last n : Nat) (t : PackedIrState) : PackedStepOutcome → Prop
  | .cont s1 => ∃ t1, PPath ir sys n t t1 ∧ Within ir sys last t t1 ∧ s1.vm = t1.vm ∧ t1.coldMidBlock = false
  | .halt code vm => ∃ n' t1 vm', PPath ir sys n' t t1 ∧ Plain ir t1 ∧ HaltsAt ir sys code vm' t1 ∧ Alike code vm vm'
  | _ => False

/-- No word of the pool stands for a call, a return or a system call. -/
theorem word_local {p : PackedIrProg} {pc stride : Nat} {tok : Token} (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : Local (p.getSlot pc) := by
  unfold decodeColdIrSlot at dec
  split at dec
  · cases dec
  · refine ⟨fun x e => ?_, fun x e => ?_, fun x e => ?_, fun e => ?_⟩ <;> (rw [e] at dec; simp [encodeColdInsn] at dec)

/-- A word that halts costs a unit, and does not abort. -/
theorem word_halt {p : PackedIrProg} {tok : Token} (h : ColdTok p.version tok) (sys : SyscallHandler) {st : PackedIrState} {code : ExitCode} {vm : VmState}
    (ho : stepToken p sys tok st false = .halt code vm) : code ≠ .syscallAbort ∧ (0 < st.vm.cu.toInt → vm.cu.toInt ≤ st.vm.cu.toInt - 1) := by
  by_cases hz : st.vm.cu ≤ 0
  · rw [stepToken, ite_eq_left hz] at ho
    cases ho
    exact ⟨by decide, fun h => absurd hz (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega)⟩
  rw [stepToken, ite_eq_right hz] at ho
  have key : ∀ (op : IrOpView) (s : PackedIrState), s.vm = st.vm → (∀ x, op ≠ .callSyscall x) → stepOpView p sys op s false = .halt code vm →
      0 < st.vm.cu.toInt → vm.cu.toInt ≤ st.vm.cu.toInt - 1 := fun op s e hs ho hv => by
    rw [← e] at hv ⊢
    exact halt_cost (op_poorer (s := s) (a := s.vm.cu) (b := 1024) p sys op false hs hv (by decide)) hv (.inl ho)
  cases h with
  | nop =>
    rw [show decodeCold nopTok = .nop 1 by decide +kernel] at ho
    refine ⟨?_, key (.nop 1) { vm := st.vm, win0 := st.win0, win1 := st.win1 } rfl (by simp) ho⟩
    rw [nop_view p sys hz] at ho; cases ho
  | @insn i tok hi he =>
    rw [decode_encodeColdInsn _ _ (hi.fits he) he] at ho
    refine ⟨?_, key (IrOpView.ofInsn i) { vm := st.vm, win0 := st.win0, win1 := st.win1 } rfl (fun x hx => ?_) ho⟩
    · cases i <;> first
        | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
        | skip
      all_goals
        simp only [IrOpView.ofInsn, stepOpView] at ho
        first
          | (cases ho; done)
          | (split at ho <;> first
              | (cases ho; done)
              | (cases ho; decide))
    · cases i <;> first
        | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
        | cases hx

/-- The same of a run of words. -/
theorem words_halt {p : PackedIrProg} (sys : SyscallHandler) : ∀ {toks : List Token} {st : PackedIrState} {code : ExitCode} {vm : VmState},
    (∀ t ∈ toks, ColdTok p.version t) → runToks p sys toks st = .halt code vm →
    code ≠ .syscallAbort ∧ (0 < st.vm.cu.toInt → vm.cu.toInt ≤ st.vm.cu.toInt - 1) := by
  intro toks
  induction toks with
  | nil => intro _ _ _ _ h; cases h
  | cons tok rest ih =>
    intro st code vm ht h
    have hg := (ht tok List.mem_cons_self).step sys st
    rw [runToks] at h
    cases ho : stepToken p sys tok st false with
    | halt c v => rw [ho] at h; cases h; exact word_halt (ht tok List.mem_cons_self) sys ho
    | contSpan => rw [ho] at h; cases h
    | haltSpan => rw [ho] at h; cases h
    | cont st1 =>
      rw [ho] at h hg
      obtain ⟨h1, h2⟩ := ih (fun t h' => ht t (List.mem_cons_of_mem _ h')) h
      refine ⟨h1, fun hv => ?_⟩
      have hc := hg.2.cu
      have e : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by rw [hc, Arm64SliceSim.cu_pred_toInt (by omega)]
      by_cases h0 : 0 < st1.vm.cu.toInt
      · have := h2 h0; omega
      · -- the next word finds no unit
        have hz : st1.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
        cases rest with
        | nil => cases h
        | cons t2 r2 =>
          change runToks p sys (t2 :: r2) st1 = _ at h
          rw [runToks, stepToken, ite_eq_left hz] at h
          cases h; omega

/-- **The words of a slice are the slice.** -/
theorem over_of_run {ir : PackedIrProg} (sys : SyscallHandler) (hop : OperandWf ir)
    (hgap : ir.cfg.enableStackFrameGaps = false) {last : Nat} : ∀ (n : Nat) {pc : Nat} {toks : List Token}, toks.length ≤ n → RunOver ir last pc toks →
    (∀ q, pc ≤ q → q < last → Whole ir last q) → ∀ {s t : PackedIrState}, SameVm s t → t.vm.pc = pc → 11 ≤ t.vm.regs.size →
    PackedIrStateValid t → Cacheless ir t → Over ir sys last toks.length t (runToks ir sys toks s) := by
  intro n
  induction n with
  | zero =>
    intro pc toks hn hr _ s t h hpc _ _ _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    cases hr
    exact ⟨t, .refl _, .stop hpc, h.1, h.2.2⟩
  | succ n ih =>
    intro pc toks hn hr hu s t hsm hpc hsz hv hca
    cases hr with
    | stop => exact ⟨t, .refl _, .stop hpc, hsm.1, hsm.2.2⟩
    | @next _ stride tok rest lt hlt dec tail =>
      have P : Plain ir t := ⟨by rw [hpc]; exact lt, hsm.2.2, by rw [hpc]; exact (word_local dec).2.1⟩
      have l : Local (ir.getSlot t.vm.pc) := by rw [hpc]; exact word_local dec
      have hval := fun (t' : PackedIrState) => (stepPackedIr_preserves_valid ir sys (st' := t') hv).1
      rcases hu pc (Nat.le_refl _) hlt with hun | ⟨E, hM, hin⟩
      · have hsame := slot_same sys hop hgap lt hun dec hsm hpc fun _ => hv
        have hm := slot_moved sys hop lt hun dec (by rw [hsm.1]; exact hpc) hsm.2.1
        have hg := (known_tok hop lt (Whole.known (.inl hun : Whole ir last pc)) dec).step sys s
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
              rintro ⟨t2, g0, g1, g2, g3⟩
              exact ⟨t2, .step P l T g0, .step (by omega) T g1, g2, g3⟩
            | halt code vm => rintro ⟨n', t2, vm', g0, f, a⟩; exact ⟨_, t2, vm', .step P l T g0, f, a⟩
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
            exact ⟨0, t, _, .refl _, P, .now ht, .refl _ _⟩
          | cont => intro hs1; exact hs1.elim
          | contSpan => intro hs1; exact hs1.elim
          | haltSpan => intro hs1; exact hs1.elim
        | contSpan => intro _ hm; exact hm.elim
        | haltSpan => intro _ hm; exact hm.elim
      · have hpos := hM.pos
        have sem := hM.sem sys hsm hpc hsz hca
        obtain ⟨rest', e, tl⟩ := run_split E hM.words hin (.next lt hlt dec tail)
        rw [e, List.length_append] at hn
        rw [e, runToks_append]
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
            rintro ⟨t2, g0, g1, g2, g3⟩
            exact ⟨t2, by rw [List.length_append, Nat.add_comm]; exact .step P l T g0, .step (by omega) T g1, g2, g3⟩
          | halt code vm => rintro ⟨n', t2, vm', g0, f, a⟩; exact ⟨_, t2, vm', .step P l T g0, f, a⟩
          | contSpan => exact id
          | haltSpan => exact id
        | halt c v => rintro ⟨vm', h1, h2⟩; exact ⟨0, t, vm', .refl _, P, h1, h2⟩
        | contSpan => exact fun h => h.elim
        | haltSpan => exact fun h => h.elim

/-- One unit buys the entire one-word slice. Its replay advances the guest PC
    and consumes that unit without needing a whole-program layout proof. -/
theorem replay_one_word :
    let p := { (default : PackedIrProg) with
      cfg := { enableStackFrameGaps := false }
      numSlots := 1
      slots := ⟨Array.replicate 16 0⟩ }
    let ir := p.setSlot 0 (.nop 1)
    let vm : VmState := { regs := Array.replicate 11 0, pc := 0, cu := 1, frames := #[], mem := default }
    let st : PackedIrState := { vm := vm }
    ColdTok ir.version nopTok ∧ ∃ t, PPath ir defaultSyscallHandler 1 st t ∧
      Within ir defaultSyscallHandler 1 st t ∧ t.vm.pc = 1 ∧ t.vm.cu = 0 := by
  intro p ir vm st
  have op : ir.getSlot 0 = .nop 1 := by decide +kernel
  have hop : OperandWf ir := by
    intro pc h
    have : pc < 1 := h
    have : pc = 0 := by omega
    subst pc
    rw [op]
    decide +kernel
  have word : decodeColdIrSlot ir 0 false = .ok (1, some nopTok) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (by decide +kernel), op]
    first | rfl | (dsimp only; rfl) | decide +kernel
  have run : RunOver ir 1 0 [nopTok] := .next (stride := 1) (by decide) (by decide) word .stop
  have whole : ∀ q, 0 ≤ q → q < 1 → Whole ir 1 q := by
    intro q _ hq
    have : q = 0 := by omega
    subst q
    exact .inl (by rw [op]; decide +kernel)
  have over := over_of_run defaultSyscallHandler hop rfl 1 (Nat.le_refl _) run whole
    (s := st) (t := st) ⟨rfl, rfl, rfl⟩ rfl (by decide) (packedIrStateValid_init _)
    (fun _ => ⟨rfl, rfl⟩)
  have done : (match runToks ir defaultSyscallHandler [nopTok] st with
      | .cont s => decide (s.vm.pc = 1) && decide (s.vm.cu = 0)
      | _ => false) = true := by decide +kernel
  generalize runToks ir defaultSyscallHandler [nopTok] st = out at over done
  cases out with
  | cont s =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at done
    obtain ⟨t, path, within, eq, -⟩ := over
    exact ⟨run_toks hop run (fun q a b => (whole q a b).known) _ List.mem_cons_self,
      t, path, within, by rw [← eq]; exact done.1, by rw [← eq]; exact done.2⟩
  | _ => cases done

section Runs
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}

/-- The host's state is about the guest's registers and memory, not about its window cache. -/
theorem live_congr {k : Nat} {n : Int} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : LiveC arch a ir plan vmE ret thunk k st n s) : LiveC arch a ir plan vmE ret thunk k t n s :=
  X64ColdSim.Live.congr e h

theorem rejoined_congr {n : Int} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : Rejoined arch a ir plan vmE ret thunk d st n s) : Rejoined arch a ir plan vmE ret thunk d t n s := by
  obtain ⟨h1, v, h2⟩ := h
  refine ⟨live_congr e h1, v, fun y => ?_⟩
  rw [h2]
  have es : ∀ off, slotVal ir.cfg st off = slotVal ir.cfg t off := fun off => by unfold slotVal; rw [e]
  unfold repaired
  simp only [es]

/-- How a replay ends, for a guest that was at the slice's first slot in `t` with `β` units more than the meter: at the rejoin label,
    in the C caller with the guest's halt, or there because the units ran out in the slice. -/
def SliceEnd (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vmE : VmState)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (β : Int) (t : PackedIrState) (s : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (∃ n t1, n ≤ blockCuSum ir d.startPc.toNat d.endPc.toNat ∧ PPath ir sys n t t1 ∧ Within ir sys d.endPc.toNat t t1 ∧ t1.coldMidBlock = false ∧
    Rejoined arch a ir plan vmE ret thunk d t1 (owed d + β - blockCuSum ir d.startPc.toNat d.endPc.toNat) s) ∨
  (∃ n t1 code vm vm', PPath ir sys n t t1 ∧ Plain ir t1 ∧ HaltsAt ir sys code vm' t1 ∧ Alike code vm vm' ∧ code ≠ .ok ∧ code ≠ .syscallAbort ∧
    Told a β code vm s) ∨
  ∃ n t1, PPath ir sys n t t1 ∧ Plain ir t1 ∧ Short ir sys β t1 ∧ ∃ vm : VmState, HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } s

/-- **The cold replay of a slice, in the program's own steps.** -/
theorem slice_steps (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d)
    (hu : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → Whole ir d.endPc.toNat q) {t : PackedIrState} {s : State}
    (hpc : t.vm.pc = d.startPc.toNat) (hcold : t.coldMidBlock = false) (hv : PackedIrStateValid t) (hca : Cacheless ir t)
    {β : Int} (hfund : (blockCuSum ir d.startPc.toNat d.endPc.toNat : Int) ≤ t.vm.cu.toInt) (hrng : -2 ^ 62 < t.vm.cu.toInt - blockCuSum ir d.startPc.toNat d.endPc.toNat - β ∧ t.vm.cu.toInt - β < 2 ^ 62)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ t1, Within ir sys d.endPc.toNat t t1 → FramePos F t1)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) t (owed d + β) s) :
    X64Arch.OReach arch H s (fun s' => SliceEnd arch a ir plan sys vmE ret thunk d β t s') := by
  have hov := fun toks (hr : RunOver ir d.endPc.toNat d.startPc.toNat toks) =>
    over_of_run sys hop hgap _ (Nat.le_refl _) hr hu (s := t) ⟨rfl, hcold, hcold⟩ hpc hL.1.1.2.1 hv hca
  obtain ⟨toks, hrun, htoks, hr⟩ := slice_replay h hS hcfg hgap hop hsw hwf himg hl R hpc
      (fun toks h1 => by rw [run_sum _ (Nat.le_refl _) h1 hu]; exact hfund) ⟨fun toks h1 => by rw [run_sum _ (Nat.le_refl _) h1 hu]; exact hrng.1, hrng.2⟩ (fun hf toks st1 h1 h2 => by
    have o := hov toks h1
    rw [h2] at o
    obtain ⟨t1, -, g1, g2, -⟩ := o
    have P := hF hf t1 g1
    exact ⟨by rw [g2]; exact P.writable, by rw [g2]; exact P.lo, by rw [g2]; exact P.hi⟩) hL
  have o := hov toks hrun
  have hlen := run_sum _ (Nat.le_refl _) hrun hu
  refine hr.mono fun s1 h1 => ?_
  rcases h1 with h1 | ⟨done, rest, st1, e1, e2, e3, h1, h2⟩
  rotate_left
  · -- a store was refused
    refine .inr (.inr ?_)
    have r0 := (runToks_ran sys (fun t ht => htoks t (by rw [e1]; exact List.mem_append_left _ ht)) e3).cu
    have hl : done.length < toks.length := by
      rw [e1, List.length_append]; have := List.length_pos_iff.mpr e2; omega
    cases hrt : runToks ir sys toks t with
    | cont s2 =>
      rw [hrt] at o
      obtain ⟨t1, g0, -, g2, -⟩ := o
      have r1 := (runToks_ran sys htoks hrt).cu
      obtain ⟨n', s', q1, q2, q3⟩ := g0.short (β := β) (by omega) (by rw [← g2]; omega)
      exact ⟨n', s', q1, q2, q3, h2⟩
    | halt code vm =>
      rw [hrt] at o
      obtain ⟨n, t1, vm', g0, P, g1, g2⟩ := o
      have hr2 : runToks ir sys rest st1 = .halt code vm := by
        rw [e1, runToks_append, e3] at hrt; exact hrt
      have hu := (words_halt sys (fun t ht => htoks t (by rw [e1]; exact List.mem_append_right _ ht)) hr2).2 (by omega)
      exact ⟨n, t1, g0, P, .inr (.inr ⟨code, vm', g1, by rw [g2.2.1]; omega⟩), h2⟩
    | contSpan => rw [hrt] at o; exact o.elim
    | haltSpan => rw [hrt] at o; exact o.elim
  rw [hlen] at h1
  revert h1 o
  cases hrt : runToks ir sys toks t with
  | cont st1 =>
    rintro ⟨t1, g0, g1, g2, g3⟩ h1
    dsimp only at h1
    rw [hlen] at g0
    exact .inl ⟨_, t1, Nat.le_refl _, g0, g1, g3, rejoined_congr g2 h1⟩
  | halt code vm =>
    rintro ⟨n, t1, vm', g0, P, g1, g2⟩ h1
    exact .inr (.inl ⟨n, t1, code, vm, vm', g0, P, g1, g2, X64ColdSim.runToks_not_ok sys htoks hrt, (words_halt sys htoks hrt).1, h1⟩)
  | contSpan => exact fun _ h1 => h1.elim
  | haltSpan => exact fun _ h1 => h1.elim

#trjitt_verify_axioms over_of_run
#trjitt_verify_axioms slice_steps

end Runs

end Trjitt.Backend.X64ColdSlice
