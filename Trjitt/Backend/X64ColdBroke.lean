import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64ColdBlockRun

/-!
# Blocks the cold stepper finishes

`broke_cold` is the `Broke` clause of the whole-program simulation for blocks of instructions and fixed-price macros: when the guest cannot pay for the block, the host runs it word by word up to the guest's halt.
`coldTakes` is the check that the pool takes the block; it is a computation on the program.
-/

namespace Trjitt.Backend.X64ColdBroke

open ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.ColdOp
open Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64MemBetween Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64WholeSim (Observed)
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdSim Trjitt.Backend.X64BlockRun

set_option maxHeartbeats 1000000

/-- The pool takes the instructions of `[s, e)` as the run of a block that charges `cost`. -/
def coldTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := ((ColdPool.init 0).appendRun ir s e cost).2

theorem go_takes (ir : PackedIrProg) (e cost : Nat) : ∀ (fuel : Nat) (p q : ColdPool) (pc count : Nat),
    (ColdPool.appendRun.go ir e cost p pc count fuel).2 = (ColdPool.appendRun.go ir e cost q pc count fuel).2 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro p q pc count
    rw [ColdPool.appendRun.go, ColdPool.appendRun.go]
    split
    · split <;> rfl
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => rfl
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split <;> rfl
        · cases pair with
          | none => rfl
          | some t => obtain ⟨w, lit⟩ := t; exact ih _ _ _ _

/-- What the pool holds has no say in whether it takes a run. -/
theorem takes_any (p : ColdPool) {ir : PackedIrProg} {s e cost : Nat} (h : coldTakes ir s e cost = true) :
    (p.appendRun ir s e cost).2 = true := (go_takes ir e cost _ p (ColdPool.init 0) s 0).trans h

section

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- **A guest that runs over words it cannot pay for halts** where the run over the words does, as far as the C caller can tell. -/
theorem fated_of_replay (hop : OperandWf ir) (hgap : ir.cfg.enableStackFrameGaps = false) {last : Nat} : ∀ (n : Nat) {pc : Nat} {toks : List Token},
    toks.length ≤ n → ColdPath ir last pc toks → (∀ q, pc ≤ q → q < last → ColdSlot ir q) → ∀ {s t : PackedIrState} {code : ExitCode} {vm : VmState},
    SameVm s t → t.vm.pc = pc → t.vm.cu.toInt ≤ toks.length → 11 ≤ t.vm.regs.size → PackedIrStateValid t → Cacheless ir t →
    replay ir sys toks s = .halt code vm → ∃ vm', Fated ir sys code vm' t ∧ Alike code vm vm' := by
  intro n
  induction n with
  | zero =>
    intro pc toks hn hl _ s t code vm hsm _ hcu _ _ _ hr
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    cases hr
    exact ⟨t.vm, .now (.now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))), by rw [hsm.1]; exact .refl _ _⟩
  | succ n ih =>
    intro pc toks hn hl hs s t code vm hsm hpc hcu hsz hv hca hr
    cases hl with
    | stop =>
      cases hr
      exact ⟨t.vm, .now (.now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))), by rw [hsm.1]; exact .refl _ _⟩
    | @next _ stride tok rest lt hlt dec tail =>
      have hval := fun (t' : PackedIrState) => (stepPackedIr_preserves_valid ir sys (st' := t') hv).1
      rcases hs pc (Nat.le_refl _) hlt with hu | ⟨E, hM⟩ | ⟨tk, hF⟩
      · -- one instruction
        have hsame := slot_same sys hop hgap lt hu dec hsm hpc fun _ => hv
        have hm := slot_moved sys hop lt hu dec (by rw [hsm.1]; exact hpc) hsm.2.1
        have hg := (cold_tok hop lt (.inl hu) dec).step sys s
        rw [replay] at hr
        revert hsame hm hr hg
        cases stepToken ir sys tok s false with
        | cont s1 =>
          cases ht : stepPackedIr ir sys t with
          | cont t1 =>
            intro hr hs1 hm hg
            obtain ⟨hz, g⟩ : _ ∧ Straightened s s1 := hg
            have T : Took ir sys 1 t t1 := .inl ⟨ht, rfl⟩
            obtain ⟨vm', f, a⟩ := ih (by rw [List.length_cons] at hn; omega) tail (fun q h1 h2 => hs q (by omega) h2) hs1 (by rw [← hs1.1]; exact hm.2.1)
              (by rw [← hs1.1, g.cu, (cu_step hz).1, hsm.1]; rw [List.length_cons] at hcu; omega) (by rw [← hs1.1, g.size, hsm.1]; exact hsz) (hval t1 ht)
              (hca.took T) hr
            exact ⟨vm', .later T f, a⟩
          | halt => intro _ hs1; exact hs1.elim
          | contSpan => intro _ hs1; exact hs1.elim
          | haltSpan => intro _ hs1; exact hs1.elim
        | halt c v =>
          cases ht : stepPackedIr ir sys t with
          | halt c' v' =>
            intro hr hs1 _ _
            obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
            cases hr
            exact ⟨_, .now (.now ht), .refl _ _⟩
          | cont => intro _ hs1; exact hs1.elim
          | contSpan => intro _ hs1; exact hs1.elim
          | haltSpan => intro _ hs1; exact hs1.elim
        | contSpan => intro _ _ hm; exact hm.elim
        | haltSpan => intro _ _ hm; exact hm.elim
      · -- a macro, all of its words or some of them
        have hpos := hM.pos
        have sem := hM.sem sys hsm hpc hsz hca
        rcases path_split E hM.words (.next lt hlt dec tail) with ⟨rest', e, tl⟩ | ⟨rest', hne, e⟩
        · rw [e, replay_append sys E rest' s hM.valid] at hr
          revert hr sem
          cases hq : runToks ir sys E s with
          | cont s1 =>
            rintro ⟨t1, T, hs1, hp1⟩ hr
            have R := runToks_ran sys hM.valid hq
            have hcu1 := R.cu
            rw [e, List.length_append] at hcu hn
            rw [hsm.1] at hcu1
            have hv1 : PackedIrStateValid t1 := valid_took hv T
            obtain ⟨vm', f, a⟩ := ih (by omega) tl (fun q h1 h2 => hs q (by omega) h2) hs1 (by rw [← hs1.1, hp1, hpc])
              (by rw [← hs1.1]; omega) (by rw [← hs1.1, R.size, hsm.1]; exact hsz) hv1 (hca.took T) hr
            exact ⟨vm', .later T f, a⟩
          | halt c v =>
            rintro ⟨vm', h1, h2⟩ hr
            cases hr
            exact ⟨vm', .now h1, h2⟩
          | contSpan => exact fun h => h.elim
          | haltSpan => exact fun h => h.elim
        · have hr' := replay_cut sys (tok :: rest) rest' s hne (fun t ht => hM.valid t (by rw [e]; exact List.mem_append_left _ ht)) (by rw [hsm.1]; exact hcu) hr
          rw [← e] at hr'
          rw [hr'] at sem
          obtain ⟨vm', h1, h2⟩ := sem
          exact ⟨vm', .now h1, h2⟩
      · -- the first half of a fused branch ends the path
        have dec' := dec
        rw [hF.dec] at dec'
        simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at dec'
        obtain ⟨rfl, rfl⟩ := dec'
        cases tail with
        | next _ _ d => exact absurd d (hF.last _ _)
        | stop =>
          obtain ⟨vm', h1, h2⟩ := hF.sem sys hsm hpc hsz (by simpa using hcu) hr
          exact ⟨vm', .now h1, h2⟩

/-- **An underfunded entry into a block of instructions and macros.** The host stands at the block's cold descriptor `j` with the debit taken.
    The guest halts where the run over the block's words does, and the host reports that halt to the C caller. The program need not be
    covered; a block with window accesses needs a guest whose window cache is right. -/
theorem cold_block_ooc (h : DriverFits ir plan) (hserv : X64StoreFault.ServesFaults H) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hcfg : plan.cfg = ir.cfg) {i j : Nat}
    (hj : j < plan.coldOocDescs.size) (eD : plan.coldOocDescs[j]! = X64Stream.header plan.blocks[i]!)
    (hnp : ¬ PureDesc ir (X64Stream.header plan.blocks[i]!))
    (hunit : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat → ColdSlot ir pc)
    (htake : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true)
    {vmE : VmState} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {st : PackedIrState} (m : X64Arch.MachineState × HostSide)
    (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hv : PackedIrStateValid st) (hca : Cacheless ir st)
    (hu : st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat)
    (hL : Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE (x64FrameBias ir plan.cfg) ret thunk
      (finalAt ir plan (oocId ir (drvInp plan) j).toNat) st plan.blocks[i]!.blockMaxCu.toNat m.1.1) :
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, StepN (arch.oracleMachine H) k m t ∧ Observed a code vm t.1.1 := by
  have hpos : 0 < plan.blocks[i]!.blockMaxCu.toNat := by
    rcases Nat.eq_zero_or_pos plan.blocks[i]!.blockMaxCu.toNat with h0 | h0
    · exact absurd (Or.inl (by show plan.blocks[i]!.blockMaxCu.toNat ≤ 1; omega)) hnp
    · exact h0
  obtain ⟨toks, hlin, hlen, hrun⟩ := compiled_ooc_run (j := j) h hserv hcfg hgap hir hop hwf himg hj (by rw [eD]; exact hnp)
    (takes_any _ (by rw [eD]; exact htake)) (by rw [eD]; exact hunit) (by rw [eD]; exact hpc) (by rw [eD]; exact hL)
  rw [eD] at hlin hlen
  have hlen' : toks.length + 1 = plan.blocks[i]!.blockMaxCu.toNat := hlen
  obtain ⟨k, t, hk, ⟨code, vm, hr, hh⟩, -⟩ := hrun m.2 m.1.2
  obtain ⟨vm', f, a1, a2, a3⟩ := fated_of_replay hop hgap _ (Nat.le_refl _) hlin hunit ⟨rfl, hcold, hcold⟩ hpc (by omega) hL.1.1.2.1 hv hca hr
  have o := Observed.of_haltRel hh
  exact ⟨code, vm', f, k, t, hk, o.clean, o.exit, o.abort, by rw [a2]; exact o.cu, by rw [a1]; exact o.haltPc, fun e => by rw [a3 e]; exact o.r0 e⟩

/-- **A block of a covered program that needs the cold stepper**: loads, stores, divisions, `lddw` and calls in any
    order. -/
theorem broke_cold (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (hnp : ¬ PureDesc ir (X64Stream.header plan.blocks[i]!))
    (hunit : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat → ColdSlot ir pc)
    (htake : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true) :
    Broke arch a ir plan fast H i := by
  intro vmE st m A hu
  obtain ⟨j, hj, eD, hL⟩ := A.live
  exact cold_block_ooc X.cov.fits X.serves X.cov.wf.noGaps X.cov.wf.toPackedIrWf X.cov.wf.operands X.abi X.img X.cfg_eq hj eD hnp hunit htake m A.pc A.cold
    A.valid A.cache hu hL

/-- What a block needs for its underfunded entry: a shared stub serves it, or it has only slots the cold path goes over
    and the pool takes it. -/
def ColdOk (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Prop :=
  PureDesc ir (X64Stream.header plan.blocks[i]!) ∨
  ((∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat → ColdSlot ir pc) ∧
    coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true)

/-- A pure block is a walk of single slots. -/
theorem pure_strides {ir : PackedIrProg} {s e : Nat} (h : isPureFixedSlotOocBlock ir s e = true) :
    ∀ q, s ≤ q → q ≤ e → Strides ir s q := by
  intro q
  induction q with
  | zero => intro h1 _; rw [Nat.le_zero.mp h1]; exact .refl _
  | succ q ih =>
    intro h1 h2
    by_cases hq : s ≤ q
    · refine (ih hq (by omega)).trans (.one ?_ (.refl _))
      exact (pure_unit (pure_slots h q hq (by omega))).1
    · rw [show s = q + 1 by omega]; exact .refl _

/-- **Every block of a covered program whose guest cannot pay** ends where the guest does. -/
theorem broke_all (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) (hc : ColdOk ir plan i) :
    Broke arch a ir plan fast H i := by
  by_cases hp : PureDesc ir (X64Stream.header plan.blocks[i]!)
  · have hB := X.bounds hi
    have B := X.cov.blocks i hi
    rcases hp with h1 | hpure
    · replace h1 : plan.blocks[i]!.blockMaxCu.toNat ≤ 1 := h1
      exact broke_unit X hi (Nat.le_antisymm h1 (X.cost_pos hi).1)
    · replace hpure : isPureFixedSlotOocBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true := hpure
      have hst := pure_strides hpure
      have hle := hB.le
      refine broke_pure X hi hpure ?_ (inner_of_pure hpure (fun pc h1 h2 => ?_) (fun pc aop h1 h2 h => ?_))
        (fun hf pc h1 h2 w dst off he => ?_) (fun hf => X.cov.fixed (.inl hf))
      · have hn := X.cov.wf.numSlots_lt
        have hwf := X.cov.wf.toPackedIrWf
        obtain ⟨cfgS, -, rfl⟩ := X.plan_eq
        exact pure_cost cfgS hwf hn hi hpure
      · cases ht : TargetCfgSim.isUnitTerminator (ir.getSlot pc) with
        | false => rfl
        | true =>
          have h3 := hB.ends X.heads X.cov.wf.operands (hst pc h1 (by omega)) (by omega)
            (by
              have hok := pure_slots hpure pc h1 (by omega)
              revert ht hok
              cases ir.getSlot pc <;> simp [TargetCfgSim.isUnitTerminator, IrOpView.isBlockTerminator, pureOk])
          rw [(pure_unit (pure_slots hpure pc h1 (by omega))).1] at h3
          omega
      · have hw := X.cov.wf.operands pc (by omega)
        rcases h with ⟨d, imm, h⟩ | ⟨d, r, h⟩ <;> rw [h] at hw <;>
          simp only [IrOpView.operandOk, Bool.and_eq_true] at hw <;> (have hw := hw.2; revert hw; cases aop <;> simp [alu32OpOk])
      · exact (B.ops pc (hst pc h1 (by omega)) (by omega)).2 hf w dst off he
  · rcases hc with hc | ⟨h1, h2⟩
    · exact absurd hc hp
    · exact broke_cold X hi hp h1 h2

/-- The same in every placement a syscall can leave. -/
theorem brokes (X : Setting arch a ir plan fast H) (hc : ∀ i, i < plan.blocks.size → ColdOk ir plan i) :
    Brokes arch a ir plan fast H :=
  ⟨fun i hi => broke_all X hi (hc i hi), fun L hL i hi => broke_all (X.moved L hL) hi (hc i hi)⟩

/-- **The compiled image simulates the program**, from the C call to the return to the C caller. -/
def compiledSim (X : Setting arch a ir plan fast H) (hc : ∀ i, i < plan.blocks.size → ColdOk ir plan i)
    (hride : RidesAll arch a ir plan fast H) :
    PackedSegmentSimSpec (arch.oracleMachine H) packedSemantics ir sys := programSim X (brokes X hc) hride

#trjitt_verify_axioms takes_any
#trjitt_verify_axioms fated_of_replay
#trjitt_verify_axioms cold_block_ooc
#trjitt_verify_axioms broke_cold
#trjitt_verify_axioms broke_all
#trjitt_verify_axioms compiledSim

end

end Trjitt.Backend.X64ColdBroke
