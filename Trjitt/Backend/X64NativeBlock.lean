import Trjitt.Backend.X64NativePair
import Trjitt.Backend.X64NativeKey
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

/-- **One slot of the copy.** -/
theorem slot_out (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {f : Nat} {T : FixedTargets}
    (hT : T.translateLoad = (drvTargets ir (drvInp plan)).translateLoad)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j [] (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s))
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat)
    (hs : NativeSlot (ir.getSlot st.vm.pc) ∨ (∃ i t, PairAt ir st.vm.pc i t) ∨ (ir.getSlot st.vm.pc).isKey = true) (hle : st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ≤ plan.blocks[i]!.endPc.toNat)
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
      Spent arch a ir plan fast vmE st.vm.pc 0 st mt.1 → Goes1 H plan fast vm0 vmE e pcN st m := fun r h0 h =>
    .after r (.inr (spent_moves X (m := (_, m.2)) (Nat.le_of_lt hlt) h (.now (stepPackedIr_cu_le_zero ir sys st h0)) rfl rfl zero_sub))
  -- out of compute inside a macro
  have short : ∀ {mt : X64Arch.MachineState} {k cost i q : Nat} {f : Nat → Nat} {next : PackedIrState} {e : EmitState} {pcN : Nat}, StepN arch.machine k m.1 mt →
      1 ≤ i → i < cost → cost ≤ 256 → q ≤ ir.numSlots → st.vm.cu.toInt = i → f i = q →
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } cost f next →
      Spent arch a ir plan fast vmE q i st mt.1 → Goes1 H plan fast vm0 vmE e pcN st m := fun r h1 h2 h3 h4 h5 h6 h7 h =>
    .after r (.inr (spent_moves X (m := (_, m.2)) h4 h (cond_short h1 h2 h5 h7) rfl h6 (rung_zero h5 (by omega))))
  -- a slot of one unit
  have unit : ir.getSlot st.vm.pc ≠ .empty → opCuMax (ir.getSlot st.vm.pc) = 1 → Local (ir.getSlot st.vm.pc) →
      (∀ {mt : X64Arch.MachineState}, ¬ st.vm.cu ≤ 0 → Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) (tick s st.vm.pc) →
        Site ir plan (tick s st.vm.pc) → X64Ext (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc).cb (compileX64CodeBuf ir plan).1 →
        Host arch a ir plan fast vmE (offAt ir plan (tick s st.vm.pc)) 1 st mt.1 →
        Goes1 H plan fast vm0 vmE (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st (mt, m.2)) →
      ∃ s', emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s =
          emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) f s' ∧
        Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s' ∧ Goes1 H plan fast vm0 vmE s' (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st m := fun n1 n2 _ next => by
    have e := go_unit (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE n1 (by rw [n2]; exact Nat.le_refl _)
    rw [e] at U ⊢
    have U1 := U.of_go
    have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick s st.vm.pc) st.vm.pc
    have w1 := w.trans (steps_tick (L := []) s st.vm.pc).2.2
    refine ⟨_, rfl, w1.trans o.2.2, ?_⟩
    obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U1.back o.1 o.2.1 o.2.2) C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact dry r1 h0 r2
    · exact .after r1 (next h0 w1 (site_of X hj w1 (U1.back o.1 o.2.1 o.2.2)) (site_of X hj (w1.trans o.2.2) U1).ext r2)
  -- a move of the frame pointer; fixed frames have none
  have moved : ∀ {mt : X64Arch.MachineState} {delta : Int32}, ¬ st.vm.cu ≤ 0 → (fast = true → False) → Local (ir.getSlot st.vm.pc) → (ir.getSlot st.vm.pc).slotSpan = 1 →
      stepPackedIr ir sys st = .cont (Arm64SliceSim.wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)) → Site ir plan (tick s st.vm.pc) → X64Ext (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc).cb (compileX64CodeBuf ir plan).1 →
      (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc).cb = X64OpSimMem.emitBump (tick s st.vm.pc).cb delta →
      Host arch a ir plan fast vmE (offAt ir plan (tick s st.vm.pc)) 1 st mt.1 →
      Goes1 H plan fast vm0 vmE (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st (mt, m.2) := fun {mt delta} h0 hq loc hsp hg S1 ext eO r2 => by
    obtain ⟨HL, hM⟩ := r2.inv.mem
    rw [eO] at ext
    obtain ⟨st', mu, k, g1, g2, g3, -, g4, g5, g6, g7, gM, -⟩ := X64OpSimMem.sim_bump (sys := sys) (n := 0) hg hM r2.rel S1.good.wf (wf_compiled hF) X.img ext r2.at_
    have T1 : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
    refine .inl ⟨1, st', k, mu, T1, X64Arch.stepN_oracle_of_machine arch H m.2 g5, G.step h0 hlt hcold loc T1,
      ⟨by rw [hsp]; exact g2, g4, ?_, g6, by unfold offAt; rw [eO]; exact g7, ⟨HL, gM⟩, fun h => (hq h).elim⟩⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by have := posOf h0; omega)]; have := posOf h0; omega
  rcases hs with hs | ⟨i', t, hp⟩ | hk
  rotate_left 2
  · exact key_out X hi hj hT w U hd hE hk hcold G C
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
      obtain ⟨mu, k3, q5, q6⟩ := spent_halts (vm' := st1.vm) X (Nat.le_of_lt lt2) p2 rfl C1.pc zero_sub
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
    rcases exit_run (sys := sys) (b0 := false) (b1 := false) (bmax := 1) (cu := 0) hF X.starts X.cfg_eq X.cov.wf X.abi X.room X.img (Nat.le_refl 1) (by decide) hop G.leaf
      (FrameSaves.kept_of_runs X.cov.wf X.sysWf (runs_of_reach G.entry G.reach) hlt)
      h0 hlt hcold
      (w1.targets.trans P.targets) St.good.wf ext tk hL with ⟨g1, g2⟩ | ⟨g0, g1, g2⟩
    · exact halts_of_exec (m := (mt, m.2)) X g1 hL (g2.mono fun _ ht => ⟨ht.1, fun _ => ht.2⟩) fun _ => G.side
    · obtain ⟨k, mu, r1, r2⟩ := of_execReach arch g2 mt.2
      have G' : Guest ir plan fast sys vm0 vmE { vm := returnedVm st st.vm.frames.back! } m.2 :=
        ⟨G.entry, G.cover, .cont G.reach g1, G.side, fun hc => by rw [G.leaf hc] at g0; exact absurd g0 (by decide), G.stack,
          fun hc f hf => G.back hc f (pop_mem (show f ∈ st.vm.frames.pop from hf)), fun f hf => G.rets f (pop_mem (show f ∈ st.vm.frames.pop from hf))⟩
      have run := X64Arch.stepN_oracle_of_machine arch H m.2 r1
      rcases r2 with ⟨e', R, r3⟩ | ⟨hcr, r2, r3⟩
      · exact return_moves X (m := (mt, m.2)) (m' := (mu, m.2)) R (Took.goes (.inl ⟨g1, rfl⟩)) run G' (fun _ => rfl) r3 (.none r3 (G.rets _ (back_mem g0)))
      · have hbk := G.back hcr _ (back_mem g0)
        obtain ⟨k', mt', r4, r5⟩ := of_execReach arch (mid_return hF (X.stepper hcr) X.abi X.room X.img hcr.1 r2 r3 hbk.1 hbk.2.1) mu.2
        exact left_moves X (m := (mt, m.2)) (m' := (mt', m.2)) (Took.goes (.inl ⟨g1, rfl⟩)) (run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r4)) G' (fun _ => rfl) hbk.1
          (live_rsp X.abi X.room hL) r5
  | nop c hc =>
    have loc : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
    rw [← hop]
    refine unit (by rw [hop]; simp) (by rw [hop]; exact hc) loc fun {mt} h0 _ _ _ r2 => ?_
    have hm : Nat.max 1 c.toNat = 1 := by
      have hc : (if c == 0 then 1 else c.toNat) = 1 := hc
      split at hc
      · rename_i h; rw [beq_iff_eq.mp h]; rfl
      · rw [hc]; rfl
    have R := X64OpSim.sim_nop arch a.codeBase (sys := sys) (n := 0) h0 hlt hcold hop (by rw [hm]; exact posOf h0) (by rw [hm]; exact r2.rel) r2.at_
    rw [hm] at R
    have eO : slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc = tick s st.vm.pc := by unfold slowOp; rw [hop]; rfl
    rw [eO, hop]
    exact goes_span (c := 1) (m := (mt, m.2)) X loc h0 hlt hcold (posOf h0) G r2 R
  | window ws wr base mo span hws =>
    have loc : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
    rw [← hop]
    refine unit (by rw [hop]; simp) (by rw [hop]; rfl) loc fun {mt} h0 _ _ _ r2 => ?_
    obtain ⟨HL, hM⟩ := r2.inv.mem
    obtain ⟨st', mu, k, g1, g2, g3, -, g4, g5, g6, g7, ⟨gM, -, -, gR, -⟩, -⟩ := X64OpSimWinGuard.sim_checkedWindow (sys := sys) (n := 0) hws hop h0 hlt hcold hM r2.rel r2.at_
    have eO : slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc = tick s st.vm.pc := by unfold slowOp; rw [hop]; rfl
    rw [eO, hop]
    have T1 : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
    refine .inl ⟨1, st', k, mu, T1, X64Arch.stepN_oracle_of_machine arch H m.2 g5, G.step h0 hlt hcold loc T1,
      ⟨g2, g4, ?_, g6, g7, ⟨HL, gM⟩, fun hq => framePos_of hM gM (by simp only [VmState.getReg, gR]) (r2.inv.frame hq)⟩⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by have := posOf h0; omega)]; have := posOf h0; omega
  | bump delta =>
    rw [← hop]
    refine unit (by rw [hop]; simp) (by rw [hop]; rfl) (by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩) fun {mt} h0 _ S1 ext r2 => ?_
    refine moved (delta := delta) h0 (fun hq => ?_) (by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; rfl) (FrameGuest.guest_frameBump h0 hlt hcold hop) S1 ext
      (by unfold slowOp; rw [hop]; unfold emitX64Op; dsimp only; rw [X64LayoutProofs.withCb_cb]; rfl) r2
    have b1 := (X.cov.fixed hq).frameOps _ hlt
    rw [hop] at b1
    exact absurd ((X.cov.fixed hq).fixed.symm.trans (b1 : ir.version.manualStackFrameBump = true)) (by decide)
  | addFrame delta =>
    have hv : ir.version.manualStackFrameBump = true := by
      have := X.cov.wf.operands _ hlt
      rw [hop] at this
      exact (by simpa [IrOpView.operandOk, wregOk] using this : _ ∧ _).2
    rw [← hop]
    refine unit (by rw [hop]; simp) (by rw [hop]; rfl) (by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩) fun {mt} h0 _ S1 ext r2 => ?_
    refine moved (delta := delta) h0 (fun hq => absurd ((X.cov.fixed hq).fixed.symm.trans hv) (by decide)) (by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; rfl)
      (FrameGuest.guest_addFrame h0 hlt hcold hop) S1 ext ?_ r2
    unfold slowOp; rw [hop]; unfold emitX64Op emitAluAt; dsimp only; rw [X64LayoutProofs.withCb_cb]
    simp only [Bool.false_eq_true, ↓reduceIte, emitX64Alu64ImmToBuf, emitX64Alu64Imm, hv]
    rfl
  | fused w32 isImm aop cond d src off x c hok hsr =>
    cases hw : fusedWritesDst aop with
    | true =>
      have e := go_halves (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) (s := s) hE hop hw
      have e2 : (IrOpView.fusedCmpBranch w32 isImm aop cond d.val.toUInt8 src off x c).slotSpan = 2 := rfl
      rw [e2] at hle ⊢
      rw [e] at U ⊢
      refine ⟨_, rfl, ?_, pair_out X hi hj w hok hsr hw hop U.of_go hd hE hcold G C⟩
      exact w.trans (walk_pair _ _ _ _ _)
    | false =>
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
        have Cs := q2.recount (st' := st) (n' := 1) rfl rfl rfl (by
          show st.vm.cu.toBitVec - _ = (st.vm.cu - 1).toBitVec - _; rw [zero_sub, Int64.toBitVec_sub]; rfl)
        exact spent_moves X (m := (mu, m.2)) (by have := hBd.le; omega) Cs (.now g1) g2 g3 (by rw [g4, Int64.toBitVec_sub]; rfl)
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
  | regs h hcs =>
    have hh := h
    cases h with
    | mk k sp ct ca r0 r1 r2 r3 a0 a1 o1 o2 =>
    have loc : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
    have hsize := C.rel.1.2.1
    have hct := X64OpSimWinMacro.macroCu_lt ct
    have hca := X64OpSimWinMacro.macroCu_lt ca
    have pct := X64OpSim.decodeMacroCu_pos ct
    have pca := X64OpSim.decodeMacroCu_pos ca
    have hmax : opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = max (decodeMacroCu ct) (decodeMacroCu ca) := rfl
    have hple := RegMacro.price_le ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1)
    have hpos := RegMacro.price_pos ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1)
    -- the macro itself, behind the debit of its dearer price
    have fire : ∀ {x : EmitState} {mt : X64Arch.MachineState}, ¬ st.vm.cu ≤ 0 → ((RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) : Nat) : Int) ≤ st.vm.cu.toInt →
        Site ir plan x → X64Ext (slowOp ir (drvInp plan).info x st.vm.pc).cb (compileX64CodeBuf ir plan).1 →
        Host arch a ir plan fast vmE (offAt ir plan x) (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1)) st mt.1 →
        Goes1 H plan fast vm0 vmE (slowOp ir (drvInp plan).info x st.vm.pc) (st.vm.pc + (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan) st (mt, m.2) := fun {x mt} h0 hf S ext r2 => by
      obtain ⟨HL, hM⟩ := r2.inv.mem
      have R := RegMacro.macro_span arch a.codeBase o1 o2 (sys := sys) (tk := x.toEmitTasks) (b := x.cb) (n := 0) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
        (plan := (drvInp plan).info) (bmax := 0) (cuB := 0) (w0 := false) (w1 := false) (slow := true) (redirect := none) hop h0 hlt hcold (srcOk_of hM (by decide)) hf
        (by rw [hop, Nat.zero_add]; exact r2.rel) S.good.wf (wf_compiled hF) ext r2.at_
      rw [hop] at R
      refine goes_span (m := (mt, m.2)) X loc h0 hlt hcold hf G r2 ?_
      unfold offAt slowOp; rw [hop]; exact R
    by_cases h1 : opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = 1
    · have := unit (by rw [hop]; simp) (by rw [hop]; exact h1) loc fun {mt} h0 _ S ext r2 => by
        rw [hop]; exact fire h0 (by have := posOf h0; omega) S ext (by rw [h1]; exact r2)
      rwa [hop] at this
    have hgt : ¬ opCuMax (ir.getSlot st.vm.pc) ≤ 1 := by rw [hop]; omega
    -- the stops lie in the program
    have stops : ∀ {t : Bool} {i : Nat}, i < opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) →
        RegMacro.stopAt k (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan (decodeMacroCu ct) (RegMacro.nextJcc ir st.vm.pc) t st.vm.pc i ≤ ir.numSlots := fun hi =>
      Nat.le_trans (RegMacro.stopAt_le (Nat.lt_of_lt_of_le hi hcs)) (Nat.le_trans hle hBd.le)
    have t1 := steps_enter (L := []) (B := fixedIds ir (drvInp plan)) s st.vm.pc
    have t3 : ∀ x : EmitState, Leaves [] x (x.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) ∧ Tidy x (x.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) ∧
        Walk (fixedIds ir (drvInp plan)) x (x.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) := fun x => ⟨inferInstance, inferInstance, inferInstance⟩
    have w1 := w.trans t1.2.2
    -- the rungs `y`, whatever they are, between the door and the debit
    have mid : ∀ {y : EmitState}, Leaves [] (enter s st.vm.pc) y ∧ Tidy (enter s st.vm.pc) y ∧ Walk (fixedIds ir (drvInp plan)) (enter s st.vm.pc) y →
        Upto ir plan j [] (slowOp ir (drvInp plan).info (y.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) st.vm.pc) →
        (∀ {m1 : X64Arch.MachineState}, ¬ st.vm.cu ≤ 0 → Upto ir plan j [] y → Host arch a ir plan fast vmE (offAt ir plan (enter s st.vm.pc)) 0 st m1.1 →
          ∃ (k' : Nat) (mt : X64Arch.MachineState), StepN arch.machine k' m1 mt ∧
            ((∃ i, 1 ≤ i ∧ i < RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) ∧ st.vm.cu.toInt = i ∧
                Spent arch a ir plan fast vmE (RegMacro.stopAt k (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan (decodeMacroCu ct) (RegMacro.nextJcc ir st.vm.pc)
                  (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) st.vm.pc i) i st mt.1) ∨
              (((RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) : Nat) : Int) ≤ st.vm.cu.toInt ∧ Host arch a ir plan fast vmE (offAt ir plan y) 0 st mt.1))) →
        Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) (slowOp ir (drvInp plan).info (y.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) st.vm.pc) ∧
        Goes1 H plan fast vm0 vmE (slowOp ir (drvInp plan).info (y.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) st.vm.pc)
          (st.vm.pc + (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan) st m := fun {y} t2 U1 rungs => by
      have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (y.withCb fun b => pay b (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) st.vm.pc
      have U2 := U1.back o.1 o.2.1 o.2.2
      have U3 := U2.back (t3 _).1 (t3 _).2.1 (t3 _).2.2
      have w2 := w1.trans t2.2.2
      have w3 := w2.trans (t3 _).2.2
      refine ⟨w3.trans o.2.2, ?_⟩
      obtain ⟨k1, m1, p1, p2⟩ := enter_run X hj w (U3.back t2.1 t2.2.1 t2.2.2) C
      rcases p2 with ⟨h0, p2⟩ | ⟨h0, p2⟩
      · exact dry p1 h0 p2
      obtain ⟨fs, next, vmR, g1, g2, -, -, -⟩ := RegMacro.macro_guest arch.profile o1 o2 (sys := sys) hop h0 hlt hcold hsize
      obtain ⟨k2, m2, q1, q2⟩ := rungs h0 U3 p2
      rcases q2 with ⟨q, b1, b2, b3, b4⟩ | ⟨b1, b2⟩
      · exact short (p1.trans q1) b1 b2 (by omega) (stops (by omega)) b3 (g2 q) g1 b4
      obtain ⟨k3, m3, c1, c2⟩ := pay_run X hj (by omega) w2 U2 b2
      exact .after ((p1.trans q1).trans c1) (fire h0 b1 (site_of X hj w3 U2) (site_of X hj (w3.trans o.2.2) U1).ext c2)
    have kinds : FixedKind k ∨ ForkKind k := by cases k <;> first | exact .inl trivial | exact .inr trivial | cases o2
    rcases kinds with hk | hk
    · have e := go_fixed (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE hop hk hgt
      rw [hop] at e
      rw [e] at U ⊢
      have hv : RegMacro.verdict st.vm k r0 r1 r2 a0 a1 = true := by cases k <;> first | rfl | exact hk.elim
      have hp : opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) := by
        rw [hv]
        have : decodeMacroCu ca ≤ decodeMacroCu ct := by
          cases k <;> first
            | exact hk.elim
            | (simp only [macroOperandOk, Bool.and_eq_true, decide_eq_true_eq] at o1; first | exact o1.2 | exact o1.1.2)
        exact Nat.max_eq_left this
      obtain ⟨g1, g2⟩ := mid (steps_ladder (L := []) (B := fixedIds ir (drvInp plan)) (enter s st.vm.pc) (st.vm.pc + ·) (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) - 1)) U.of_go
        fun {m1} h0 U3 p2 => by
          obtain ⟨k2, m2, q1, q2⟩ := ladder_run X hj (opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) - 1) (by omega) w1 U3 (fun _ h => absurd h List.not_mem_nil) (posOf h0) p2
          refine ⟨k2, m2, q1, q2.imp (fun ⟨i, c1, c2, c3, c4⟩ => ⟨i, c1, by omega, c3, ?_⟩) fun ⟨c1, c2⟩ => ⟨by omega, c2⟩⟩
          have : RegMacro.stopAt k (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan (decodeMacroCu ct) (RegMacro.nextJcc ir st.vm.pc)
              (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) st.vm.pc i = st.vm.pc + i := by cases k <;> first | rfl | exact hk.elim
          rw [this]; exact c4
      exact ⟨_, rfl, g1, g2⟩
    · have e := go_cond (ir := ir) (p := (drvInp plan).info) (T := T) (fuel := f) s hE hop hk hgt
      rw [hop] at e
      rw [e] at U ⊢
      have hgr := grew_forkCmp r0 r1 r2 a0 a1 k
      obtain ⟨g1, g2⟩ := mid (steps_forked (B := fixedIds ir (drvInp plan)) (enter s st.vm.pc) (forkCmp r0 r1 r2 a0 a1 k) hgr (forkCc a0 k) _ (decodeMacroCu ca) (decodeMacroCu ct)) U.of_go
        fun {m1} h0 U3 p2 => forked_run X hj pca pct (by omega) (by omega) (fork_decides arch.profile st.vm hk o1 _) hgr w1 U3 (posOf h0) p2
      exact ⟨_, rfl, g1, g2⟩

/-! ## The block -/

/-- **The slot that ends the copy.** -/
theorem close_moves (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {f : Nat} {T : FixedTargets}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (hS : copyS1 ir plan j = (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s).withCb
      (fun b => emitJmpFixup b (resolveJumpTarget (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s).targets
        plan.blocks[i]!.endPc.toNat)))
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat) (hs : Closes (ir.getSlot st.vm.pc))
    (hcold : st.coldMidBlock = false) (G : Guest ir plan fast sys vm0 vmE st m.2) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    Moves arch a ir plan fast H vm0 st m := by
  have hBd := X.bounds hi
  have hlt : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hE hBd.le
  have hF := X.cov.fits
  have P := placed_ooc hF X.starts hj
  have hz : emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s = slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc := by
    by_cases he : ir.getSlot st.vm.pc = .empty
    · exact go_empty s hE he
    · have h3 : opCuMax (ir.getSlot st.vm.pc) = 1 ∧ (ir.getSlot st.vm.pc).slotSpan = (ir.getSlot st.vm.pc).slotStride ∧ (ir.getSlot st.vm.pc).isBlockTerminator = true := by
        revert hs he; generalize ir.getSlot st.vm.pc = op; intro hs he
        cases hs <;> first | exact absurd rfl he | exact ⟨rfl, rfl, rfl⟩
      rw [go_unit s hE he (Nat.le_of_eq h3.1), h3.2.1, hBd.ends X.heads X.cov.wf.operands hd hE h3.2.2]
      exact go_end _ (Nat.le_refl _)
  rw [hz] at hS
  have o := steps_slow (ir := ir) (L := []) (B := fixedIds ir (drvInp plan)) (drvInp plan).info (tick s st.vm.pc) st.vm.pc
  have w1 := w.trans (steps_tick (L := []) s st.vm.pc).2.2
  have U1 : Upto ir plan j [] (slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc) := by
    generalize slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc = z at hS
    exact ⟨by rw [hS]; infer_instance, by rw [hS]; infer_instance, by rw [hS]; infer_instance⟩
  obtain ⟨k, mt, r1, r2⟩ := tick_run X hj w (U1.back o.1 o.2.1 o.2.2) C
  refine Moves.trans (m1 := (mt, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1) ?_
  rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
  · exact spent_moves X (m := (mt, m.2)) (Nat.le_of_lt hlt) r2 (.now (stepPackedIr_cu_le_zero ir sys st h0)) rfl rfl zero_sub
  have St := site_of X hj w1 (U1.back o.1 o.2.1 o.2.2)
  have ext := (site_of X hj (w1.trans o.2.2) U1).ext
  have hj' : j + 1 ≤ (drvInp plan).info.coldOocDescs.size := hj
  have h5 := oocW ir (drvInp plan) (j + 1) ((drvInp plan).info.coldOocDescs.size - (j + 1))
  rw [Nat.add_sub_cancel' hj'] at h5
  have tk := (U1.walk.tasks.trans h5.tasks).trans (walk_midPhase 0 ir (drvInp plan) _).tasks
  have tx := U1.walk.tasks.trans (copy_tasks hj)
  have hT := w1.targets.trans P.targets
  have hL : LiveIn arch a ir plan vmE (offAt ir plan (tick s st.vm.pc)) st 1 mt.1 := ⟨r2.rel, r2.at_, r2.inv.mem⟩
  -- the copy writes what a block of this one slot would
  have ee : slowOp ir (drvInp plan).info (tick s st.vm.pc) st.vm.pc = slotOut ir (hotPlan (drvInp plan)) 1 false false st.vm.pc 0 (tick s st.vm.pc) := by
    unfold slowOp slotOut
    revert hs; generalize ir.getSlot st.vm.pc = op; intro hs
    cases hs <;> rfl
  have w2 := w1.trans o.2.2
  by_cases hop : Transfers ir (ir.getSlot st.vm.pc)
  · have hen : st.vm.pc + 1 = plan.blocks[i]!.endPc.toNat := by
      have := hBd.ends X.heads X.cov.wf.operands hd hE hop.stride.2.1
      rwa [hop.stride.1] at this
    rw [← hen] at hS
    rw [ee] at ext tk tx w2 hS
    exact transfer_moves X hi (m := (mt, m.2)) (cu := 0) (bmax := 1) hd hE hop rfl h0 hcold hT St.good.wf ext tk tx rfl (.copy i j hi hj w2 hS hen) G hL (fun _ h => nomatch h) (fun _ h => nomatch h)
  · rw [ee] at ext tx
    have trap : ∀ {vm' : VmState}, slotOut ir (hotPlan (drvInp plan)) 1 false false st.vm.pc 0 (tick s st.vm.pc) =
          ((tick s st.vm.pc).allocFaultStub st.vm.pc.toUInt32 (refundOf 1 0) .invalidCallTarget 0 faultKindUnsupported).1.withCb (fun b => emitJmpFixup b
            ((tick s st.vm.pc).allocFaultStub st.vm.pc.toUInt32 (refundOf 1 0) .invalidCallTarget 0 faultKindUnsupported).2) →
        stepPackedIr ir sys st = .halt .invalidCallTarget vm' → vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1 →
        Moves arch a ir plan fast H vm0 st (mt, m.2) := fun hout hg hvm =>
      fails_of_exec X (m := (mt, m.2)) hg (by decide) hL
        (trap_run hF X.cov.wf.numSlots_lt X.abi X.room X.img (Nat.le_refl 1) (by decide) hout hvm hlt St.good.wf ext tx hL)
    generalize hop' : ir.getSlot st.vm.pc = op at hs hop
    have hg := Arm64SliceSim.stepPackedIr_hot (sys := sys) h0 hlt hcold hop'
    cases hs with
    | empty => exact trap (by unfold slotOut; rw [hop']; rfl) (hg.trans rfl) ⟨rfl, rfl, rfl⟩
    | call t =>
      have hv : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = true := Bool.not_eq_false _ ▸ hop
      refine trap (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) ?_ ?_ ⟨rfl, rfl, rfl⟩
      · unfold slotOut; rw [hop']; unfold emitX64Op; simp only [hv, Bool.true_or, ↓reduceIte]
      · rw [hg]; simp only [stepOpView, hv, ↓reduceIte]
    | syscall | callReg => exact absurd trivial hop

theorem strides_next {x y : Nat} (h : Strides ir x y) (hlt : x < y) : Strides ir (x + (ir.getSlot x).slotStride) y := by
  cases h with
  | refl => omega
  | step h => exact h

/-- **The slots of the copy, one after the other.** -/
theorem copy_run (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {T : FixedTargets}
    (hT : T.translateLoad = (drvTargets ir (drvInp plan)).translateLoad)
    (slots : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat → CopySlot ir q) :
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
    by_cases hc : Closes (ir.getSlot st.vm.pc)
    · exact close_moves X hi hj w hS hd hE hc hcold G C
    have hs : NativeSlot (ir.getSlot st.vm.pc) ∨ (∃ i t, PairAt ir st.vm.pc i t) ∨ (ir.getSlot st.vm.pc).isKey = true := (slots _ hd hE).imp_right fun h => h.resolve_left hc
    have hst : (ir.getSlot st.vm.pc).slotStride = (ir.getSlot st.vm.pc).slotSpan := by
      rcases hs with hs | ⟨i', t, hp⟩ | hk
      rotate_left 2
      · obtain ⟨_, _, _, _, _, _, K⟩ := keyAt_of X.cov.wf (Nat.lt_of_lt_of_le hE (X.bounds hi).le) hcold G.cacheless hk
        obtain ⟨_, _, _, _, hop⟩ := K.op
        rw [hop]; rfl
      · exact hs.stride
      · have h2 := (hp.halves X.cov.wf.toPackedIrWf X.cov.wf.operands (Nat.lt_of_lt_of_le hE (X.bounds hi).le)).span
        rw [h2.1, h2.2.1]
    have hl' : Strides ir (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) plan.blocks[i]!.endPc.toNat := by
      rw [← hst]; exact strides_next hl hE
    have hd' : Strides ir plan.blocks[i]!.startPc.toNat (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) := by rw [← hst]; exact hd.snoc
    have U : Upto ir plan j [] (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s) := by
      generalize emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s = z at hS
      exact ⟨by rw [hS]; infer_instance, by rw [hS]; infer_instance, by rw [hS]; infer_instance⟩
    obtain ⟨s', e, w', h⟩ := slot_out X hi hj hT w U hd hE hs hl'.le hcold G C
    rcases h with h | h
    case inr => exact h
    obtain ⟨c, st', k, mt, t1, t2, G', C'⟩ := h
    rw [e] at hS
    by_cases hend : st.vm.pc + (ir.getSlot st.vm.pc).slotSpan = plan.blocks[i]!.endPc.toNat
    · rw [go_end _ (Nat.le_of_eq hend.symm)] at hS
      rw [hend] at C'
      rw [← C'.pc] at hS
      exact copy_behind X (m' := (mt, m.2)) hi hj w' hS t1.goes t2 G' C'.pc (fun _ => C'.cold) ⟨C'.rel, C'.at_, C'.inv.mem⟩
    · have hp := slotSpan_pos (ir.getSlot st.vm.pc)
      have := hl'.le
      rw [← C'.pc] at hS hd' hl' hend this
      exact Moves.before (m1 := (mt, m.2)) t1.goes t2 (ih s' st' (mt, m.2) w' hS hd' hl' (by omega) (by have := C'.pc; omega) C'.cold G' (Cursor.host C'))

/-! ## The descriptor -/

/-- What the emitter writes for a block the pool does not take. -/
theorem native_desc {d : ColdOocBlockDesc} (hd : plan.coldOocDescs[j]! = d) (hnp : ¬ PureDesc ir d)
    (hno : X64ColdBroke.runTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat = false) :
    ∃ x : EmitState, (∀ L, Leaves L (copyS0 ir plan j) x) ∧ Tidy (copyS0 ir plan j) x ∧ (∀ B, Walk B (copyS0 ir plan j) x) ∧ x.cb = (copyS0 ir plan j).cb ∧
      ∃ T : FixedTargets, T.translateLoad = (drvTargets ir (drvInp plan)).translateLoad ∧ copyS1 ir plan j = (emitX64ColdOocDesc.go ir (drvInp plan).info d.endPc.toNat T d.startPc.toNat (d.endPc.toNat - d.startPc.toNat + 1)
          (x.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 d.blockMaxCu))).withCb
        fun b => emitJmpFixup b (resolveJumpTarget (emitX64ColdOocDesc.go ir (drvInp plan).info d.endPc.toNat T d.startPc.toNat (d.endPc.toNat - d.startPc.toNat + 1)
          (x.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 d.blockMaxCu))).targets d.endPc.toNat) := by
  have hb : ¬ ((decide (d.blockMaxCu.toNat ≤ 1) || isPureFixedSlotOocBlock ir d.startPc.toNat d.endPc.toNat) = true) := fun hx => hnp (by
    rcases Bool.or_eq_true _ _ ▸ hx with h1 | h1
    · exact .inl (of_decide_eq_true h1)
    · exact .inr h1)
  have hc : ((copyS0 ir plan j).appendColdRun ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat).2.2 = false := by
    rcases copyS0 ir plan j with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩
    unfold EmitState.appendColdRun
    split
    case isFalse => rfl
    rename_i hr
    simp only [EmitState.offerColdRun, ColdOp.appendAt_eq]
    exact (X64ColdBroke.go_takes ir _ _ _ crp (ColdOp.ColdPool.init 0) _ 0).trans (X64ColdBroke.runTakes_no hr hno)
  refine ⟨((copyS0 ir plan j).appendColdRun ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat).1, fun _ => inferInstance, inferInstance, fun _ => inferInstance, ?_,
    (sOoc ir (drvInp plan) j).targets, by rw [X64ColdOoc.sOoc_targets], ?_⟩
  · exact X64DriverWalk.appendColdRun_cb _ _ _ _ _
  · show emitX64ColdOocDesc ir (drvInp plan).info (sOoc ir (drvInp plan) j) plan.coldOocDescs[j]! (oocId ir (drvInp plan) j) = _
    rw [hd]
    unfold emitX64ColdOocDesc
    dsimp only
    rw [ite_eq_right hb, ite_eq_right (by rw [hc]; decide)]

/-- **An underfunded entry into a block with a native copy** is matched, whether or not the units see the guest through. -/
theorem native_moves (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hnp : ¬ PureDesc ir (X64Stream.header plan.blocks[i]!))
    (hno : X64ColdBroke.runTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = false)
    (hl : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat)
    (slots : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat → CopySlot ir q)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (A : AtCold arch a ir plan fast vmE i st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  obtain ⟨j, hj, eD, hL⟩ := A.live
  obtain ⟨x, x1, x2, x3, x4, T, hT, hS⟩ := native_desc (plan := plan) (j := j) eD hnp hno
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
    (copy_run X hi hj hT slots _ y st (mt, m.2) wy hS (by rw [A.pc]; exact .refl _) hl (by rw [A.pc]; exact hB.lt) (by omega) A.cold G C1)

end Sim

#trjitt_verify_axioms slot_out
#trjitt_verify_axioms close_moves
#trjitt_verify_axioms copy_run
#trjitt_verify_axioms native_moves

end Trjitt.Backend.X64Native
