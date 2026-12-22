import Trjitt.Backend.X64NativeRun
import Trjitt.Backend.X64ColdTakes
import Trjitt.Backend.X64PairSlots

/-!
# From the cold descriptor through the copy

`slot_out` is one slot of the copy: its meter code, then its operation. `copy_run` chains the slots, `native_moves` enters at the cold
descriptor and leaves at the label of the block's end.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (udiv64Clob sliceOp_macro sim_emitX64Op_constUdiv64)
open Trjitt.Emit.ConstDiv (Udiv64Magic chooseUdiv64Magic)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless PairAt pairInsns storePairInsns)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64OpSim (SpanStep)

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {i j : Nat} {L : List Nat}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

theorem Upto.of_go {p : MachPlan} {e pc f : Nat} {T : FixedTargets} (U : Upto ir plan j L (emitX64ColdOocDesc.go ir p e T pc f s)) : Upto ir plan j L s :=
  U.back (leaves_coldGo ir p e T f pc s (.refl _ _)) (tidy_coldGo ir p e T f pc s (.refl _)) (walk_coldOocGo ir p e T f pc s (.refl _ _))

theorem steps_slow {B : Nat} (p : MachPlan) (s : EmitState) (pc : Nat) :
    Leaves L s (slowOp ir p s pc) ∧ Tidy s (slowOp ir p s pc) ∧ Walk B s (slowOp ir p s pc) := ⟨inferInstance, inferInstance, inferInstance⟩

/-- A pair in the copy: each access behind a check and a debit of its own. -/
theorem go_pair {p : MachPlan} {e pc f : Nat} {T : FixedTargets} (h : pc < e) {i : Insn} {t : ColdOp.Token × ColdOp.Token} (hp : PairAt ir pc i t) :
    emitX64ColdOocDesc.go ir p e T pc (f + 1) s = emitX64ColdOocDesc.go ir p e T (pc + 2) f
      (slowOp ir p (tick (emitX64Op ir p (tick s pc) pc (IrOpView.ofInsn i) 1 0 false false false none) (pc + 1)) (pc + 1)) := by
  obtain ⟨j, hp, -, -⟩ := hp
  have h1 : ∀ {k : MacroKind} {ws r1 r2 r3 : UInt8} {a0 a1 : UInt32}, ¬ opCuMax (.macroOp k 2 2 2 ws r1 r2 r3 a0 a1) ≤ 1 := fun {k ws r1 r2 r3 a0 a1} => by
    show ¬ 2 ≤ 1; decide
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  unfold slowOp
  rcases hp with hp | hp
  · unfold pairInsns at hp
    split at hp
    case h_2 => cases hp
    rename_i hs
    split at hp
    case h_2 => cases hp
    rename_i ht
    split at hp
    case isFalse => cases hp
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases hp
    simp only [hs, ht, h1, show ∀ {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}, (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1 == .empty) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold storePairInsns at hp
    split at hp
    case h_2 => cases hp
    rename_i hs
    split at hp
    case h_2 => cases hp
    rename_i ht
    split at hp
    case isFalse => cases hp
    rename_i hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, -⟩ := hq
    cases hp
    simp only [hs, ht, h1, show ∀ {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}, (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1 == .empty) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The price of a macro is taken. -/
theorem pay_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {n : Nat} (hn : n < 2 ^ 31) {ms : X64Arch.MachineState}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (s.withCb fun b => pay b n))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      Host arch a ir plan fast vmE (offAt ir plan (s.withCb fun b => pay b n)) n st mt.1 := by
  have G := site_of X hj w (U.back inferInstance inferInstance inferInstance)
  have ext := (site_of X hj (w.trans inferInstance) U).ext
  rw [X64LayoutProofs.withCb_cb] at ext
  obtain ⟨k, mt, r1, r2⟩ := pay_host (a := arch) (n := n) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled X.cov.fits) G.good.wf hn ext C
  exact ⟨k, mt, r1, by unfold offAt; rw [X64LayoutProofs.withCb_cb]; exact r2⟩

theorem zero_sub {x : BitVec 64} : x - BitVec.ofNat 64 0 = x := BitVec.sub_zero x

/-- The meter balance at a rung. -/
theorem rung_zero {x : Int64} {i : Nat} (h : x.toInt = i) (hi : i < 2 ^ 31) : x.toBitVec - BitVec.ofNat 64 i = (0 : Int64).toBitVec := by
  have e : x.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toInt_eq (by
    rw [BitVec.toInt_ofNat']; exact Eq.trans h (Int.bmod_eq_of_le (by omega) (by omega)).symm)
  rw [e, BitVec.sub_self]; rfl

/-- **One slot of the copy.** -/
theorem slot_out (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {f : Nat} {T : FixedTargets}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j [] (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s))
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat)
    (hs : NativeSlot (ir.getSlot st.vm.pc) ∨ ∃ i t, PairAt ir st.vm.pc i t) (hle : st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ≤ plan.blocks[i]!.endPc.toNat)
    (hcold : st.coldMidBlock = false) (G : Guest ir plan fast sys vm0 vmE st m.2) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    ∃ s', emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s =
        emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) f s' ∧
      Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s' ∧ Goes1 H plan fast vm0 vmE s' (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st m := by
  have hBd := X.bounds hi
  have hlt : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hE hBd.le
  have hF := X.cov.fits
  have posOf : ¬ st.vm.cu ≤ 0 → 0 < st.vm.cu.toInt := fun h => by
    rw [Int64.le_iff_toInt_le] at h; have : ¬ st.vm.cu.toInt ≤ 0 := h; omega
  -- out of compute in front of the slot
  have dry : ∀ {mt : X64Arch.MachineState} {k : Nat} {e : EmitState} {pcN : Nat}, StepN arch.machine k m.1 mt → st.vm.cu ≤ 0 →
      Spent arch a ir plan fast vmE j st.vm.pc 0 st mt.1 → Goes1 H plan fast vm0 vmE e pcN st m := fun r h0 h =>
    .after r (.inr (spent_moves X hj (m := (_, m.2)) hlt h (.now (stepPackedIr_cu_le_zero ir sys st h0)) rfl rfl zero_sub))
  -- out of compute inside a macro
  have short : ∀ {mt : X64Arch.MachineState} {k cost q : Nat} {f : Nat → Nat} {next : PackedIrState} {e : EmitState} {pcN : Nat}, StepN arch.machine k m.1 mt →
      1 ≤ q → q < cost → cost ≤ 256 → st.vm.pc + q < ir.numSlots → st.vm.cu.toInt = q → (∀ i, f i = st.vm.pc + i) →
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } cost f next →
      Spent arch a ir plan fast vmE j (st.vm.pc + q) q st mt.1 → Goes1 H plan fast vm0 vmE e pcN st m := fun r h1 h2 h3 h4 h5 h6 h7 h =>
    .after r (.inr (spent_moves X hj (m := (_, m.2)) h4 h (cond_short h1 h2 h5 h7) rfl (h6 _) (rung_zero h5 (by omega))))
  rcases hs with hs | ⟨i', t, hp⟩
  rotate_left
  · have h2 := hp.halves X.cov.wf.toPackedIrWf X.cov.wf.operands hlt
    obtain ⟨-, -, lt2, -, -⟩ := (hp.macro X.cov.wf.toPackedIrWf X.cov.wf.operands hlt).words
    rw [h2.span.1]
    rw [go_pair hE hp] at U ⊢
    obtain ⟨x, hx⟩ : ∃ x, x = emitX64Op ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc (IrOpView.ofInsn i') 1 0 false false false none := ⟨_, rfl⟩
    rw [← hx] at U ⊢
    have U3 := U.of_go
    have o3 := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick x (st.vm.pc + 1)) (st.vm.pc + 1)
    have U2 := U3.back o3.1 o3.2.1 o3.2.2
    have o2 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) x (st.vm.pc + 1)
    have U1 := U2.back o2.1 o2.2.1 o2.2.2
    have o1 : Leaves [] (tick s st.vm.pc) x ∧ Tidy (tick s st.vm.pc) x ∧ Walk (fixedIds ir (drvInp plan)) (tick s st.vm.pc) x := by
      rw [hx]; exact ⟨inferInstance, inferInstance, inferInstance⟩
    have w1 := w.trans (steps_tick (L := []) s st.vm.pc).2.2
    have wx := w1.trans o1.2.2
    refine ⟨_, rfl, (wx.trans o2.2.2).trans o3.2.2, ?_⟩
    have live : LiveIn arch a ir plan vmE _ st 0 m.1.1 := ⟨C.rel, C.at_, C.inv.mem⟩
    obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U1.back o1.1 o1.2.1 o1.2.2) C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact dry r1 h0 r2
    have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
    have pos := posOf h0
    have ends : ∀ {code : ExitCode} {vm vm' : VmState} {mu : X64Arch.MachineState} {K : Nat}, HaltsAt ir sys code vm' st → Alike code vm vm' → code ≠ .ok →
        StepN (arch.oracleMachine H) K m (mu, m.2) → HaltRel a code vm mu.1 → Goes1 H plan fast vm0 vmE
          (slowOp ir (drvInp plan).info (tick x (st.vm.pc + 1)) (st.vm.pc + 1)) (st.vm.pc + 2) st m := fun q1 q2 q3 q4 q5 =>
      .inr (.inr (ends_of_run X (.now q1) q2 q3 live q4 q5))
    rcases pair_first (m := (mt, m.2)) (cu := 0) (bmax := 1) X G.valid G.cacheless (placed_ooc hF X.starts hj) (copy_tasks hj) w1 (by decide) (Nat.le_refl 1) hp hx
      U1.walk hlt hcold (by omega) r2 with ⟨st1, m1, k1, q1, hv1, q2, C1⟩ | ⟨code, vm, vm', m1, k1, q1, q2, q3, q4, q5⟩
    case inr => exact ends q1 q2 q3 (run.trans q4) q5
    obtain ⟨k2, m2, p1, p2⟩ := tick_run (st := st1) (ms := m1) X hj wx U2 (Cursor.host C1)
    have run2 := (run.trans q2).trans (X64Arch.stepN_oracle_of_machine arch H m.2 p1)
    have hsz : 11 ≤ st.vm.regs.size := C.rel.1.2.1
    rcases p2 with ⟨g0, p2⟩ | ⟨g0, p2⟩
    · obtain ⟨vm', q3, q4⟩ := pair_dry X G.cacheless hp hlt hcold hsz q1 g0
      obtain ⟨mu, k3, q5, q6⟩ := spent_halts (vm' := st1.vm) X hj lt2 p2 rfl C1.pc zero_sub
      exact ends q3 q4 (by decide) (run2.trans (X64Arch.stepN_oracle_of_machine arch H m.2 q5)) q6
    · have hp1 := C1.pc
      have E := op_end (m := (m2, m.2)) (st := st1) X hj hv1 (wx.trans o2.2.2) (by rw [hp1]; exact U3) rfl (by rw [hp1]; exact h2.copy2) (by rw [hp1]; exact lt2) C1.cold g0 p2
      rcases pair_join (m := (m2, m.2)) X G.cacheless hp hlt hcold hsz (copy_tasks hj) q1 hp1 C1.cold hv1 E with
        ⟨st', mu, k', t1, t2, t3⟩ | ⟨code, vm, vm', mu, k', t1, t2, t3, t4, t5⟩
      · rw [hp1] at t3
        exact .inl ⟨2, st', _, mu, t1, run2.trans t2, G.step h0 hlt hcold h2.loc t1, t3⟩
      · exact ends t1 t2 t3 (run2.trans t4) t5
  generalize hop : ir.getSlot st.vm.pc = op at hs hle ⊢
  cases hs with
  | op h =>
    obtain ⟨u1, u2, -⟩ := copyOp_unit h
    have e := go_unit (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE (by rw [hop]; exact u2) (by rw [hop, u1]; exact Nat.le_refl _)
    rw [hop] at e
    rw [e] at U ⊢
    have U1 := U.of_go
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick s st.vm.pc) st.vm.pc
    have w1 := w.trans (steps_tick (L := []) s st.vm.pc).2.2
    refine ⟨_, rfl, w1.trans o.2.2, ?_⟩
    obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U1.back o.1 o.2.1 o.2.2) C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact dry r1 h0 r2
    · have E := op_end (m := (mt, m.2)) X hj G.valid w1 U1 hop h hlt hcold h0 r2
      rw [hop] at E
      exact .after r1 (goes_end (m := (mt, m.2)) X hi hj hd hE (by rw [hop]; exact copyOp_local h) h0 hlt hcold G r2 E)
  | exit =>
    have e := go_unit (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE (by rw [hop]; simp) (by rw [hop]; exact Nat.le_refl 1)
    rw [hop] at e
    rw [e] at U ⊢
    have U1 := U.of_go
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick s st.vm.pc) st.vm.pc
    have w1 := w.trans (steps_tick (L := []) s st.vm.pc).2.2
    refine ⟨_, rfl, w1.trans o.2.2, ?_⟩
    obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U1.back o.1 o.2.1 o.2.2) C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact dry r1 h0 r2
    refine .after r1 (.inr ?_)
    have St := site_of X hj w1 (U1.back o.1 o.2.1 o.2.2)
    have P := placed_ooc hF X.starts hj
    have ee : slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc = slotOut ir (hotPlan (drvInp plan)) 1 false false st.vm.pc 0 (tick s st.vm.pc) := by
      unfold slowOp slotOut; rw [hop]; rfl
    have ext := (site_of X hj (w1.trans o.2.2) U1).ext
    have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
    have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
    rw [Nat.add_sub_cancel' hj'] at h5
    have tk := (U1.walk.tasks.trans h5.tasks).trans (walk_midPhase 0 ir (drvInp plan) _).tasks
    rw [ee] at ext tk
    have hL : LiveIn arch a ir plan vmE (offAt ir plan (tick s st.vm.pc)) st 1 mt.1 := ⟨r2.rel, r2.at_, r2.inv.mem⟩
    rcases exit_run (sys := sys) (b0 := false) (b1 := false) (bmax := 1) (cu := 0) hF X.starts X.cov.wf X.abi X.room X.img (Nat.le_refl 1) (by decide) hop G.leaf h0 hlt hcold
      (w1.targets.trans P.targets) St.good.wf ext tk hL with ⟨g1, g2⟩ | ⟨g0, g1, g2⟩
    · exact halts_of_exec (m := (mt, m.2)) X g1 hL (g2.mono fun _ ht => ⟨ht.1, fun _ => ht.2⟩)
    · obtain ⟨k, mu, r1, r2⟩ := of_execReach arch g2 mt.2
      have G' : Guest ir plan fast sys vm0 vmE { vm := returnedVm st st.vm.frames.back! } m.2 :=
        ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => by rw [G.leaf hc] at g0; exact absurd g0 (by decide), G.stack,
          fun hc f hf => G.back hc f (pop_mem (show f ∈ st.vm.frames.pop from hf)), fun f hf => G.rets f (pop_mem (show f ∈ st.vm.frames.pop from hf))⟩
      have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
      rcases r2 with ⟨b, e', hBe, r2, r3⟩ | ⟨hcr, r2, r3⟩
      · exact behind_moves X (m := (mt, m.2)) (m' := (mu, m.2)) hBe (Took.goes (.inl ⟨g1, rfl⟩)) run G' r2 (fun _ => rfl) r3 (.none r3 (G.rets _ (back_mem g0)))
      · have hbk := G.back hcr _ (back_mem g0)
        obtain ⟨k', mt', r4, r5⟩ := of_execReach arch (mid_return hF (X.stepper hcr) X.abi X.room X.img hcr.1 r2 r3 hbk.1 hbk.2.1) mu.2
        exact left_moves X (m := (mt, m.2)) (m' := (mt', m.2)) (Took.goes (.inl ⟨g1, rfl⟩)) (run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r4)) G' (fun _ => rfl) hbk.1
          (live_rsp X.abi X.room hL) r5
  | test w32 isImm aop cond d src off x c hok hsr hw =>
    have e := go_test (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE hop hw
    have e2 : (IrOpView.fusedCmpBranch w32 isImm aop cond d.val.toUInt8 src off x c).slotSpan = 2 := rfl
    rw [e2] at hle ⊢
    rw [e] at U ⊢
    have U1 := U.of_go
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick (tick s st.vm.pc) (st.vm.pc + 1)) st.vm.pc
    have t1 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) s st.vm.pc
    have t2 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) (tick s st.vm.pc) (st.vm.pc + 1)
    have w1 := w.trans t1.2.2
    have w2 := w1.trans t2.2.2
    have U2 := U1.back o.1 o.2.1 o.2.2
    refine ⟨_, rfl, w2.trans o.2.2, ?_⟩
    obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U2.back t2.1 t2.2.1 t2.2.2) C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact dry r1 h0 r2
    have hpos := posOf h0
    -- the guest with one unit taken
    have hcu1 := Arm64SliceSim.cu_pred_toInt (cu := st.vm.cu) (by omega)
    have C1 := recount (st' := { st with vm := { st.vm with cu := st.vm.cu - 1 } }) (n' := 0) r2 rfl rfl rfl (by
      show (st.vm.cu - 1).toBitVec - _ = _; rw [zero_sub, Int64.toBitVec_sub]; rfl)
    obtain ⟨k', mu, q1, q2⟩ := tick_run X hj w1 U2 C1
    rcases q2 with ⟨h1, q2⟩ | ⟨h1, q2⟩
    · -- it runs out between the test and the branch
      refine .after (r1.trans q1) (.inr ?_)
      have hand : aop = .and := by cases aop <;> first | rfl | (cases hw; done)
      have hv : ∃ vm', stepPackedIr ir sys st = .halt .outOfCompute vm' ∧ vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc + 1 ∧ vm'.cu = st.vm.cu - 1 := by
        rw [Arm64SliceSim.stepPackedIr_hot h0 hlt hcold hop]
        subst hand
        have h1' : st.vm.cu - 1 ≤ 0 := h1
        cases w32 <;> cases isImm <;>
          simp only [stepOpView, evalAlu32, evalAlu64, fusedWritesDst, h1', Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl, rfl⟩
      obtain ⟨vm', g1, g2, g3, g4⟩ := hv
      obtain ⟨u, hu, Cu⟩ := q2
      have Cs := recount (st' := st) (n' := 1) Cu rfl rfl rfl (by
        show st.vm.cu.toBitVec - _ = (st.vm.cu - 1).toBitVec - _; rw [zero_sub, Int64.toBitVec_sub]; rfl)
      exact spent_moves X hj (m := (mu, m.2)) (by have := hBd.le; omega) ⟨u, hu, Cs⟩ (.now g1) g2 g3 (by rw [g4, Int64.toBitVec_sub]; rfl)
    · have h1' : ¬ (st.vm.cu - 1) ≤ 0 := h1
      have hcu2 : (2 : Int) ≤ st.vm.cu.toInt := by
        rw [Int64.le_iff_toInt_le, hcu1] at h1'; have : ¬ (st.vm.cu.toInt - 1 ≤ 0) := h1'; omega
      have C2 := recount (st' := st) (n' := 2) q2 rfl rfl rfl (by
        show st.vm.cu.toBitVec - 2#64 = (st.vm.cu - 1).toBitVec - 1#64; rw [Int64.toBitVec_sub]; show _ = _ - 1#64 - 1#64; bv_omega)
      have P := placed_ooc hF X.starts hj
      have ee : slowOp ir (drvInp plan).info (tick (tick s st.vm.pc) (st.vm.pc + 1)) st.vm.pc =
          slotOut ir (drvInp plan).info 2 false false st.vm.pc 0 (tick (tick s st.vm.pc) (st.vm.pc + 1)) := by
        unfold slowOp slotOut; rw [hop]; cases aop <;> first | rfl | (cases hw; done)
      have ctx : BlockCtx ir.version ir (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase))
          (drvTargets ir (drvInp plan)) 2 := ⟨X.cov.wf.operands, X.cov.wf.noGaps, rfl, rfl, x64FrameBias_bound _ _, by decide⟩
      have E := slot_step (g := m.2) (ms := mu) (cu := 0) (xmm := #[]) ctx X.image P w2 (by rw [← ee]; exact U1.walk)
        (by rw [hop]; exact .fused w32 isImm aop cond d src off x c hok hsr) hlt (by rw [hop]; exact Nat.le_refl 2) ⟨rfl, hcold, hcu2, C2.rel, C2.at_, C2.inv⟩
      rw [← ee] at E
      have e3 : opCuMax (ir.getSlot st.vm.pc) = 2 ∧ (ir.getSlot st.vm.pc).slotSpan = 2 := by rw [hop]; exact ⟨rfl, rfl⟩
      rw [e3.1, e3.2] at E
      exact .after (r1.trans q1) (goes_end (m := (mu, m.2)) X hi hj hd hE (by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩) h0 hlt hcold G C2 E)
  | fixed h h1 hcs =>
    have hk : ∃ k sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 ∧ FixedKind k ∧ opCuMax op ≤ 256 := by
      have small : ∀ x y : UInt8, max (decodeMacroCu x) (decodeMacroCu y) ≤ 256 := fun x y => by
        have := X64OpSimWinMacro.macroCu_lt x; have := X64OpSimWinMacro.macroCu_lt y; omega
      cases h <;> exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, trivial, small _ _⟩
    obtain ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, ho, hk, h256⟩ := hk
    have e := go_fixed (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE (hop.trans ho) hk (by rw [hop]; omega)
    rw [hop] at e
    rw [e] at U ⊢
    have U1 := U.of_go
    have t1 := steps_enter (L := []) (B := fixedIds ir (drvInp plan)) s st.vm.pc
    have t2 := steps_ladder (L := []) (B := fixedIds ir (drvInp plan)) (enter s st.vm.pc) st.vm.pc (opCuMax op - 1)
    have t3 : ∀ x : EmitState, Leaves [] x (x.withCb fun b => pay b (opCuMax op)) ∧ Tidy x (x.withCb fun b => pay b (opCuMax op)) ∧
        Walk (fixedIds ir (drvInp plan)) x (x.withCb fun b => pay b (opCuMax op)) := fun x => ⟨inferInstance, inferInstance, inferInstance⟩
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info
      ((ladder (enter s st.vm.pc) st.vm.pc (opCuMax op - 1)).withCb fun b => pay b (opCuMax op)) st.vm.pc
    have U2 := U1.back o.1 o.2.1 o.2.2
    have U3 := U2.back (t3 _).1 (t3 _).2.1 (t3 _).2.2
    have w1 := w.trans t1.2.2
    have w2 := w1.trans t2.2.2
    have w3 := w2.trans (t3 _).2.2
    refine ⟨_, rfl, w3.trans o.2.2, ?_⟩
    obtain ⟨k1, m1, p1, p2⟩ := enter_run X hj w (U3.back t2.1 t2.2.1 t2.2.2) C
    rcases p2 with ⟨h0, p2⟩ | ⟨h0, p2⟩
    · exact dry p1 h0 p2
    have hg : ∃ next, stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (opCuMax op) (fun k => st.vm.pc + k) next := by
      obtain ⟨d, v, -, g⟩ := macro_guest h ir sys { st with coldMidBlock := false }
      exact ⟨_, (Arm64SliceSim.stepPackedIr_hot h0 hlt hcold hop).trans g⟩
    obtain ⟨next, hg⟩ := hg
    obtain ⟨k2, m2, q1, q2⟩ := ladder_run (pc := st.vm.pc) X hj (opCuMax op - 1) (by omega) w1 U3 (fun _ h => absurd h List.not_mem_nil) (posOf h0) p2
    rcases q2 with ⟨q, a1', a2, a3, a4⟩ | ⟨a1', a2⟩
    · have hq : q < op.slotSpan := Nat.lt_of_lt_of_le (by omega : q < opCuMax op) hcs
      exact short (p1.trans q1) a1' (by omega) h256 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hle) hBd.le) a3 (fun _ => rfl) hg a4
    obtain ⟨k3, m3, b1, b2⟩ := pay_run X hj (by omega) w2 U2 a2
    obtain ⟨HL, hM⟩ := b2.inv.mem
    have S3 := site_of X hj w3 U2
    have S4 := site_of X hj (w3.trans o.2.2) U1
    have R := macro_emitX64Op arch a.codeBase (sys := sys) (tk := ((ladder (enter s st.vm.pc) st.vm.pc (opCuMax op - 1)).withCb fun b => pay b (opCuMax op)).toEmitTasks)
      (b := ((ladder (enter s st.vm.pc) st.vm.pc (opCuMax op - 1)).withCb fun b => pay b (opCuMax op)).cb) (n := 0)
      (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable) (plan := (drvInp plan).info) (bmax := 0) (cuB := 0) (w0 := false) (w1 := false) (slow := true)
      (redirect := none) (ir := ir) (st := st) (by rw [hop]; exact h) h0 hlt hcold (srcOk_of hM (by decide)) (by rw [hop]; omega)
      (by rw [hop, Nat.zero_add]; exact b2.rel) S3.good.wf (wf_compiled hF) S4.ext b2.at_
    have R := X64OpSimMacro.SpanStep.weaken (fun _ _ _ _ h => h.1) R
    rw [hop] at R
    refine .after ((p1.trans q1).trans b1) (goes_span (c := opCuMax op) (m := (m3, m.2)) X (by rw [hop, ho]; exact ⟨by simp, by simp, by simp, by simp⟩) h0 hlt hcold (by omega) G b2 (by
      unfold offAt slowOp; rw [hop]; exact R))
  | fork h h1 hcs h4 =>
    obtain ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, ho, hk⟩ := fork_shape h
    have hmax : opCuMax op = max (decodeMacroCu ct) (decodeMacroCu ca) := by rw [ho]; rfl
    have hct := X64OpSimWinMacro.macroCu_lt ct
    have hca := X64OpSimWinMacro.macroCu_lt ca
    have pct := X64OpSim.decodeMacroCu_pos ct
    have pca := X64OpSim.decodeMacroCu_pos ca
    have hsp : (if sp.toNat == 0 then 1 else sp.toNat) ≠ 4 := by rw [span_eq k sp ct ca r0 r1 r2 r3 a0 a1, ← ho]; exact h4
    have e := go_cond (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE (hop.trans ho) hk (by rw [hop]; omega) hsp
    rw [hop] at e
    rw [e] at U ⊢
    have U1 := U.of_go
    have hgr := grew_forkCmp r1 r2 a0 a1 k
    have t1 := steps_enter (L := []) (B := fixedIds ir (drvInp plan)) s st.vm.pc
    have t2 := steps_forked (B := fixedIds ir (drvInp plan)) (enter s st.vm.pc) st.vm.pc (forkCmp r1 r2 a0 a1 k) hgr (forkCc a0 k) (decodeMacroCu ca) (decodeMacroCu ct)
    obtain ⟨x, hx⟩ : ∃ x, x = forked (enter s st.vm.pc) (forkCmp r1 r2 a0 a1 k) (forkCc a0 k) st.vm.pc (decodeMacroCu ca) (decodeMacroCu ct) := ⟨_, rfl⟩
    rw [← hx] at U1 t2 ⊢
    have t3 : Leaves [] x (x.withCb fun b => pay b (opCuMax op)) ∧ Tidy x (x.withCb fun b => pay b (opCuMax op)) ∧
        Walk (fixedIds ir (drvInp plan)) x (x.withCb fun b => pay b (opCuMax op)) := ⟨inferInstance, inferInstance, inferInstance⟩
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (x.withCb fun b => pay b (opCuMax op)) st.vm.pc
    have U2 := U1.back o.1 o.2.1 o.2.2
    have U3 := U2.back t3.1 t3.2.1 t3.2.2
    have w1 := w.trans t1.2.2
    have w2 := w1.trans t2.2.2
    have w3 := w2.trans t3.2.2
    refine ⟨_, rfl, w3.trans o.2.2, ?_⟩
    obtain ⟨k1, m1, p1, p2⟩ := enter_run X hj w (U3.back t2.1 t2.2.1 t2.2.2) C
    rcases p2 with ⟨h0, p2⟩ | ⟨h0, p2⟩
    · exact dry p1 h0 p2
    obtain ⟨k', sp', ct', ca', r0', r1', r2', r3', a0', a1', tkn, rho, g, next, ho', -, hrho, hc, hg, hf, sim⟩ := fork_guest (sys := sys) h hop h0 hlt hcold h4 arch.profile
    cases ho.symm.trans ho'
    obtain ⟨k2, m2, q1, q2⟩ := forked_run (tkn := tkn) X hj pca pct (by omega) (by omega) hrho (hc _) hgr w1 (by rw [← hx]; exact U3) (posOf h0) p2
    rw [← hx] at q2
    have hcost : (if tkn then decodeMacroCu ct else decodeMacroCu ca) ≤ opCuMax op ∧ 1 ≤ (if tkn then decodeMacroCu ct else decodeMacroCu ca) := by
      cases tkn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rcases q2 with ⟨q, b1, b2, b3, b4⟩ | ⟨b1, b2⟩
    · exact short (p1.trans q1) b1 b2 (by omega)
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le b2 hcost.1) hcs) _) hle) hBd.le) b3 hf hg b4
    obtain ⟨k3, m3, c1, c2⟩ := pay_run X hj (by omega) w2 U2 b2
    have S3 := site_of X hj w3 U2
    have S4 := site_of X hj (w3.trans o.2.2) U1
    have R := sim arch a.codeBase _ (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (x.withCb fun b => pay b (opCuMax op)).toEmitTasks (drvInp plan).info m3 b1 c2.rel S3.good.wf (wf_compiled hF) S4.ext c2.at_
    exact .after ((p1.trans q1).trans c1) (goes_span (m := (m3, m.2)) X (by rw [hop, ho]; exact ⟨by simp, by simp, by simp, by simp⟩) h0 hlt hcold b1 G c2 R)

/-! ## The block -/

/-- Behind the last slot, on to the label of the block's end. -/
theorem copy_end (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {st' : PackedIrState}
    {c k : Nat} {mt : X64Arch.MachineState} (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (hS : copyS1 ir plan j = s.withCb fun b => emitJmpFixup b (resolveJumpTarget s.targets plan.blocks[i]!.endPc.toNat))
    (t1 : Took ir sys c st st') (t2 : StepN (arch.oracleMachine H) k m (mt, m.2)) (G : Guest ir plan fast sys vm0 vmE st' m.2)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) 0 plan.blocks[i]!.endPc.toNat st' mt.1) : Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have P := placed_ooc hF X.starts hj
  have wJ : Walk (fixedIds ir (drvInp plan)) s (copyS1 ir plan j) := by rw [hS]; infer_instance
  have Gs := P.good_at w wJ
  have ext := P.ext
  rw [hS, X64LayoutProofs.withCb_cb, w.targets, P.targets] at ext
  obtain ⟨j1, j2, j3⟩ := compiled_jump hF plan.blocks[i]!.endPc.toNat
  have eid := jumpId_eq hF (T := drvTargets ir (drvInp plan)) rfl plan.blocks[i]!.endPc.toNat
  obtain ⟨mu, r1, r2⟩ := jump_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled hF) hF.bytes Gs.wf ⟨by rw [eid]; exact j1, by rw [eid]; exact j2.1, by rw [eid]; exact j3⟩ ext (Cursor.host C)
  rw [eid] at r2
  refine Moves.arrive X (m' := (mu, m.2)) t1.goes (t2.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r1)) G C.pc (fun _ => C.cold) ?_
    ⟨r2.rel, r2.at_, r2.inv.mem⟩
  have hB := X.bounds hi
  rcases hB.stop with h | h
  · exact .inl h
  · have := hB.le
    by_cases he : plan.blocks[i]!.endPc.toNat = ir.numSlots
    · exact .inl he
    · exact .inr ⟨by omega, h⟩

theorem strides_next {x y : Nat} (h : Strides ir x y) (hlt : x < y) : Strides ir (x + (ir.getSlot x).slotStride) y := by
  cases h with
  | refl => omega
  | step h => exact h

/-- **The slots of the copy, one after the other.** -/
theorem copy_run (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {T : FixedTargets}
    (slots : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat → NativeSlot (ir.getSlot q) ∨ ∃ i t, PairAt ir q i t) :
    ∀ (f : Nat) (s : EmitState) (st : PackedIrState) (m : X64Arch.MachineState × HostSide),
    Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s →
    copyS1 ir plan j = (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc f s).withCb
      (fun b => emitJmpFixup b (resolveJumpTarget (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc f s).targets
        plan.blocks[i]!.endPc.toNat)) →
    Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc → Strides ir st.vm.pc plan.blocks[i]!.endPc.toNat → st.vm.pc < plan.blocks[i]!.endPc.toNat →
    plan.blocks[i]!.endPc.toNat - st.vm.pc < f → st.coldMidBlock = false → Guest ir plan fast sys vm0 vmE st m.2 →
    Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1 → Moves arch a ir plan fast H vm0 st m := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ f ih =>
    intro s st m w hS hd hl hE hf hcold G C
    have hs := slots _ hd hE
    have hst : (ir.getSlot st.vm.pc).slotStride = (ir.getSlot st.vm.pc).slotSpan := by
      rcases hs with hs | ⟨i', t, hp⟩
      · exact hs.stride
      · have h2 := (hp.halves X.cov.wf.toPackedIrWf X.cov.wf.operands (Nat.lt_of_lt_of_le hE (X.bounds hi).le)).span
        rw [h2.1, h2.2.1]
    have hl' : Strides ir (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) plan.blocks[i]!.endPc.toNat := by
      rw [← hst]; exact strides_next hl hE
    have hd' : Strides ir plan.blocks[i]!.startPc.toNat (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) := by rw [← hst]; exact hd.snoc
    have U : Upto ir plan j [] (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s) := by
      generalize emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s = z at hS
      exact ⟨by rw [hS]; infer_instance, by rw [hS]; infer_instance, by rw [hS]; infer_instance⟩
    obtain ⟨s', e, w', h⟩ := slot_out X hi hj w U hd hE hs hl'.le hcold G C
    rcases h with h | h
    case inr => exact h
    obtain ⟨c, st', k, mt, t1, t2, G', C'⟩ := h
    rw [e] at hS
    by_cases hend : st.vm.pc + (ir.getSlot st.vm.pc).slotSpan = plan.blocks[i]!.endPc.toNat
    · rw [go_end _ (Nat.le_of_eq hend.symm)] at hS
      rw [hend] at C'
      exact copy_end X hi hj w' hS t1 t2 G' C'
    · have hp := slotSpan_pos (ir.getSlot st.vm.pc)
      have := hl'.le
      rw [← C'.pc] at hS hd' hl' hend this
      exact Moves.before (m1 := (mt, m.2)) t1.goes t2 (ih s' st' (mt, m.2) w' hS hd' hl' (by omega) (by have := C'.pc; omega) C'.cold G' (Cursor.host C'))

/-! ## The descriptor -/

/-- What the emitter writes for a block the pool does not take. -/
theorem native_desc {d : ColdOocBlockDesc} (hd : plan.coldOocDescs[j]! = d) (hnp : ¬ PureDesc ir d)
    (hno : X64ColdBroke.coldTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat = false) :
    ∃ x : EmitState, (∀ L, Leaves L (copyS0 ir plan j) x) ∧ Tidy (copyS0 ir plan j) x ∧ (∀ B, Walk B (copyS0 ir plan j) x) ∧ x.cb = (copyS0 ir plan j).cb ∧
      ∃ T, copyS1 ir plan j = (emitX64ColdOocDesc.go ir (drvInp plan).info d.endPc.toNat T d.startPc.toNat (d.endPc.toNat - d.startPc.toNat + 1)
          (x.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 d.blockMaxCu))).withCb
        fun b => emitJmpFixup b (resolveJumpTarget (emitX64ColdOocDesc.go ir (drvInp plan).info d.endPc.toNat T d.startPc.toNat (d.endPc.toNat - d.startPc.toNat + 1)
          (x.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 d.blockMaxCu))).targets d.endPc.toNat) := by
  have hb : ¬ ((decide (d.blockMaxCu.toNat ≤ 1) || isPureFixedSlotOocBlock ir d.startPc.toNat d.endPc.toNat) = true) := fun hx => hnp (by
    rcases Bool.or_eq_true _ _ ▸ hx with h1 | h1
    · exact .inl (of_decide_eq_true h1)
    · exact .inr h1)
  have hc : ((copyS0 ir plan j).appendColdRun ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat).2.2 = false := by
    rcases copyS0 ir plan j with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩
    simp only [EmitState.appendColdRun, ColdOp.appendAt_eq]
    exact (X64ColdBroke.go_takes ir _ _ _ crp (ColdOp.ColdPool.init 0) _ 0).trans hno
  refine ⟨((copyS0 ir plan j).appendColdRun ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat).1, fun _ => inferInstance, inferInstance, fun _ => inferInstance, ?_,
    (sOoc ir (drvInp plan) j).targets, ?_⟩
  · rcases copyS0 ir plan j with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩; rfl
  · show emitX64ColdOocDesc ir (drvInp plan).info (sOoc ir (drvInp plan) j) plan.coldOocDescs[j]! (oocId ir (drvInp plan) j) = _
    rw [hd]
    unfold emitX64ColdOocDesc
    dsimp only
    rw [ite_eq_right hb, ite_eq_right (by rw [hc]; decide)]

/-- **An underfunded entry into a block with a native copy** is matched, whether or not the units see the guest through. -/
theorem native_moves (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hnp : ¬ PureDesc ir (X64Stream.header plan.blocks[i]!))
    (hno : X64ColdBroke.coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = false)
    (hl : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat)
    (slots : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat → NativeSlot (ir.getSlot q) ∨ ∃ i t, PairAt ir q i t)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (A : AtCold arch a ir plan fast vmE i st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  obtain ⟨j, hj, eD, hL⟩ := A.live
  obtain ⟨x, x1, x2, x3, x4, T, hS⟩ := native_desc (plan := plan) (j := j) eD hnp hno
  have hc31 := (X.cost_pos hi).2.1
  obtain ⟨y, hy⟩ : ∃ y, y = x.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 plan.blocks[i]!.blockMaxCu) := ⟨_, rfl⟩
  have hS : copyS1 ir plan j = (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T plan.blocks[i]!.startPc.toNat
      (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) y).withCb fun b => emitJmpFixup b (resolveJumpTarget
      (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T plan.blocks[i]!.startPc.toNat
        (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) y).targets plan.blocks[i]!.endPc.toNat) := by rw [hy]; exact hS
  have wxy : ∀ B, Walk B x y := fun B => by rw [hy]; infer_instance
  have wy := (x3 (fixedIds ir (drvInp plan))).trans (wxy _)
  have P := placed_ooc hF X.starts hj
  have wE : Walk (fixedIds ir (drvInp plan)) y (copyS1 ir plan j) := by
    have g := walk_coldOocGo (B := fixedIds ir (drvInp plan)) ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T
      (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) plan.blocks[i]!.startPc.toNat y (.refl _ _)
    rw [hS]; exact g.trans inferInstance
  have Gx := P.good_at (x3 _) ((wxy _).trans wE)
  have ext := P.ext_at wy wE
  rw [hy, X64LayoutProofs.withCb_cb] at ext
  have L := compiled_ooc hF (i := j) hj
  have C0 : Host arch a ir plan fast vmE (offAt ir plan x) plan.blocks[i]!.blockMaxCu.toNat st m.1.1 := by
    have e : offAt ir plan x = finalAt ir plan (oocId ir (drvInp plan) j).toNat := by
      unfold offAt finalAt; rw [L.offset, x4, markTargetHere_cb]
    rw [e]; exact ⟨hL.1, hL.2.1, hL.2.2, A.frame⟩
  obtain ⟨k, mt, r1, r2⟩ := refund_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled hF) Gx.wf hc31 ext C0
  have C1 : Host arch a ir plan fast vmE (offAt ir plan y) 0 st mt.1 := by unfold offAt; rw [hy, X64LayoutProofs.withCb_cb]; exact r2
  have hB := X.bounds hi
  rw [← A.pc] at hS hl
  exact Moves.trans (m1 := (mt, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1)
    (copy_run X hi hj slots _ y st (mt, m.2) wy hS (by rw [A.pc]; exact .refl _) hl (by rw [A.pc]; exact hB.lt) (by omega) A.cold G C1)

end Sim

#trjitt_verify_axioms slot_out
#trjitt_verify_axioms copy_run
#trjitt_verify_axioms native_moves

end Trjitt.Backend.X64Native
