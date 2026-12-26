import Trjitt.Ir.FastFrontend
import Trjitt.Ir.PassBase

/-! Semantic coverage for pruning. Machine-plan well-formedness alone would
    also hold for an empty block array. The result here is positive coverage
    of every leader entered by the optimized packed machine. -/
namespace Trjitt.Backend.Reach

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.FastFrontend

private theorem walk_spec (p : PackedIrProg) (done : BitSet) :
    ∀ fuel todo seen, seen.bytes.size = (p.numSlots + 7) / 8 →
      walk p fuel todo seen = some done →
      (∀ i, seen.test i = true → done.test i = true) ∧
      (∀ i ∈ todo, i < p.numSlots → done.test i = true) ∧
      (∀ pc, seen.test pc = false → done.test pc = true →
        (∀ r, p.getSlot pc ≠ .callReg r) ∧
        (∀ i ∈ successors pc (p.getSlot pc), i < p.numSlots → done.test i = true)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo seen hsz he
    cases todo with
    | nil =>
      simp only [walk, Option.some.injEq] at he
      subst done
      refine ⟨fun _ h => h, by simp, ?_⟩
      intro pc h0 h1
      rw [h0] at h1
      cases h1
    | cons => cases he
  | succ fuel ih =>
    intro todo seen hsz he
    cases todo with
    | nil =>
      simp only [walk, Option.some.injEq] at he
      subst done
      refine ⟨fun _ h => h, by simp, ?_⟩
      intro pc h0 h1
      rw [h0] at h1
      cases h1
    | cons pc todo =>
      rw [walk] at he
      split at he
      · rename_i fresh
        dsimp only at he
        split at he
        · cases he
        obtain ⟨mono, pending, closed⟩ := ih _ _ (by rw [BitSet.size_set, hsz]) he
        refine ⟨fun i hi => mono i (BitSet.test_set_mono _ _ _ hi), ?_, ?_⟩
        · intro i hi hiLt
          rcases List.mem_cons.mp hi with rfl | ht
          · exact mono _ (BitSet.test_set_self _ _ (by omega))
          · exact pending i (List.mem_append_right _ ht) hiLt
        · intro q hq hdone
          by_cases eq : pc = q
          · subst q
            refine ⟨?_, fun i hi hiLt => pending i (List.mem_append_left _ hi) hiLt⟩
            intro r hop
            rename_i no
            apply no
            rw [hop]
          · exact closed q ((BitSet.test_set_ne _ _ _ eq).trans hq) hdone
      · rename_i skip
        obtain ⟨mono, pending, closed⟩ := ih _ _ hsz he
        refine ⟨mono, ?_, closed⟩
        intro i hi hiLt
        rcases List.mem_cons.mp hi with eq | ht
        · subst i
          apply mono
          cases hf : seen.test pc with
          | true => rfl
          | false => exact False.elim (skip ⟨hiLt, hf⟩)
        · exact pending i ht hiLt

private def Live (p : PackedIrProg) (cfg : CfgSummary) (pc : Nat) : Prop :=
  pc < p.numSlots → keep (mask p cfg) pc = true

private theorem closed (p : PackedIrProg) (cfg : CfgSummary) :
    Live p cfg p.entryPc ∧
    ∀ pc, pc < p.numSlots → Live p cfg pc →
      ∀ i ∈ successors pc (p.getSlot pc), Live p cfg i := by
  unfold Live mask
  cases h : walk p (2 * p.numSlots + 1) [p.entryPc] (BitSet.empty p.numSlots) with
  | none => simp [keep]
  | some done =>
    obtain ⟨_, pending, succ⟩ := walk_spec p done _ _ _ (BitSet.size_empty _) h
    exact ⟨pending _ (by simp), fun pc hpc hkeep => (succ pc (bitSet_test_empty _ _) (hkeep hpc)).2⟩

private theorem edge_mem (p : PackedIrProg) (pc i : Nat) (h : HasFlowEdge p pc i) :
    i ∈ successors pc (p.getSlot pc) := by
  unfold HasFlowEdge at h
  cases hop : p.getSlot pc <;> rw [hop] at h
  all_goals try solve
    | exact False.elim h
    | simpa only [successors, IrOpView.slotStride, IrOpView.slotSpan, List.mem_cons,
        List.not_mem_nil, or_false] using h
  rename_i k sp _ _ _ _ _ _ _ _
  have hz : (sp.toNat == 0) = (sp == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact @UInt8.toNat_inj sp 0
  cases k <;> simpa [successors, IrOpView.slotStride, IrOpView.slotSpan, hz] using h

/-- Includes the continuations of every pending call, even during recursion. -/
private structure Safe (p : PackedIrProg) (cfg : CfgSummary) (st : PackedIrState) : Prop where
  regs : RegsWf st.vm
  warm : st.coldMidBlock = false
  pc : Live p cfg st.vm.pc
  stack : ∀ fr ∈ st.vm.frames.toList, Live p cfg fr.returnPc

/-- An actual packed execution prefix, including multi-slot operations. -/
inductive Runs (p : PackedIrProg) (sys : SyscallHandler) : PackedIrState → Prop
  | entry {vm} : EntryState p vm → Runs p sys { vm }
  | next {s t} : Runs p sys s → stepPackedIr p sys s = .cont t → Runs p sys t
  | span {s t d sv} : Runs p sys s → stepPackedIr p sys s = .contSpan d t sv → Runs p sys t

/-- An execution prefix on whose way the units may be set to any value. Where a guest can stand does not depend on them. -/
inductive Nearly (p : PackedIrProg) (sys : SyscallHandler) : PackedIrState → Prop
  | entry {vm} : EntryState p vm → Nearly p sys { vm }
  | next {s t} : Nearly p sys s → stepPackedIr p sys s = .cont t → Nearly p sys t
  | span {s t d sv} : Nearly p sys s → stepPackedIr p sys s = .contSpan d t sv → Nearly p sys t
  | units {s} (c : Int64) : Nearly p sys s → Nearly p sys { s with vm := { s.vm with cu := c } }

theorem Runs.nearly {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState} (run : Runs p sys s) : Nearly p sys s := by
  induction run with
  | entry h => exact .entry h
  | next _ he ih => exact .next ih he
  | span _ he ih => exact .span ih he

private def Continues (r : PackedStepOutcome) (st : PackedIrState) : Prop :=
  r = .cont st ∨ ∃ d sv, r = .contSpan d st sv

private theorem safe_step {p : PackedIrProg} {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hn : (mask p (buildBlockBoundsCfg p)).isSome = true)
    {s t : PackedIrState} (hs : Safe p (buildBlockBoundsCfg p) s)
    (step : Continues (stepPackedIr p sys s) t) : Safe p (buildBlockBoundsCfg p) t := by
  unfold stepPackedIr at step
  split at step
  · rcases step with h | ⟨_, _, h⟩ <;> cases h
  split at step
  · rcases step with h | ⟨_, _, h⟩ <;> cases h
  rename_i hpc
  have lt : s.vm.pc < p.numSlots := by omega
  let st := { s with coldMidBlock := false }
  simp only [hs.warm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at step
  have hreg := stepOpView_preserves_regsWf p sys hsys (p.getSlot s.vm.pc)
    (st := st) (st' := t) false hs.regs
  have regs : RegsWf t.vm := by
    rcases step with h | ⟨d, sv, h⟩
    · exact hreg.1 h
    · exact hreg.2 d sv h
  have succ := (closed p (buildBlockBoundsCfg p)).2 s.vm.pc lt hs.pc
  by_cases hi : ∃ tgt, p.getSlot s.vm.pc = .callImm tgt
  · obtain ⟨tgt, hop⟩ := hi
    rw [hop] at step succ
    simp only [stepOpView, IrOpView.slotSpan] at step
    split at step
    · rcases step with h | ⟨_, _, h⟩ <;> cases h
    split at step
    · rcases step with h | ⟨_, _, h⟩ <;> cases h
    rcases step with h | ⟨_, _, h⟩
    · injection h with eq
      subst t
      refine ⟨regs, rfl, succ tgt.toNat (by simp [successors]), ?_⟩
      intro fr hf
      simp only [PackedIrState.clearWins, Array.toList_push, List.mem_append,
        List.mem_singleton] at hf
      rcases hf with old | rfl
      · exact hs.stack fr old
      · exact succ (s.vm.pc + 1) (by simp [successors])
    · cases h
  by_cases hc : ∃ hash, p.getSlot s.vm.pc = .callSyscall hash
  · obtain ⟨hash, hop⟩ := hc
    rw [hop] at step succ
    simp only [stepOpView, IrOpView.slotSpan] at step
    cases he : sys hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } with
    | halt _ _ =>
      rw [he] at step
      rcases step with h | ⟨_, _, h⟩ <;> cases h
    | cont vm =>
      rw [he] at step
      have hw := hsys hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } vm hs.regs he
      rcases step with h | ⟨_, _, h⟩
      · injection h with eq
        subst t
        refine ⟨regs, rfl, ?_, ?_⟩
        · simp only [PackedIrState.clearWins, hw.2.1]
          exact succ _ (by simp [successors, IrOpView.slotStride])
        · simp only [PackedIrState.clearWins, hw.2.2]
          exact hs.stack
      · cases h
  by_cases hx : p.getSlot s.vm.pc = .exit
  · rw [hx] at step
    simp only [stepOpView] at step
    split at step
    · rename_i hpos
      rcases step with h | ⟨_, _, h⟩
      · injection h with eq
        subst t
        refine ⟨regs, rfl, hs.stack s.vm.frames.back! ?_, ?_⟩
        · change s.vm.frames[s.vm.frames.size - 1]! ∈ s.vm.frames.toList
          rw [getElem!_pos _ _ (by omega)]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
        · intro fr hf
          simp only [PackedIrState.clearWins, Array.toList_pop] at hf
          exact hs.stack fr (List.dropLast_subset _ hf)
      · cases h
    · rcases step with h | ⟨_, _, h⟩ <;> cases h
  have hr : ∀ r, p.getSlot s.vm.pc ≠ .callReg r := by
    have hl := hs.pc lt
    unfold mask at hl hn
    cases hw : walk p (2 * p.numSlots + 1) [p.entryPc] (BitSet.empty p.numSlots) with
    | none => rw [hw] at hn; cases hn
    | some bs =>
      rw [hw] at hl
      exact ((walk_spec p bs _ _ _ (BitSet.size_empty _) hw).2.2 _ (bitSet_test_empty _ _) hl).1
  have hf := stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot s.vm.pc)
    (st := st) (st' := t) rfl (not_exists.mp hi) (not_exists.mp hc) hr hx
  have hedge := stepOpView_hasFlowEdge p sys st t s.vm.pc rfl
    (not_exists.mp hi) (not_exists.mp hc) hr hx
  have both : (t.coldMidBlock = false ∧ t.vm.frames = st.vm.frames) ∧
      HasFlowEdge p s.vm.pc t.vm.pc := by
    rcases step with h | ⟨d, sv, h⟩
    · exact ⟨hf.1 h, hedge.1 h⟩
    · exact ⟨hf.2 d sv h, hedge.2 d sv h⟩
  refine ⟨regs, both.1.1, succ _ (edge_mem _ _ _ both.2), ?_⟩
  rw [both.1.2]
  exact hs.stack

theorem Nearly.kept {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Nearly p sys s) (lt : s.vm.pc < p.numSlots) :
    keep (mask p (buildBlockBoundsCfg p)) s.vm.pc = true := by
  cases hn : (mask p (buildBlockBoundsCfg p)).isSome with
  | false =>
    cases he : mask p (buildBlockBoundsCfg p) with
    | none => rfl
    | some _ => rw [he] at hn; cases hn
  | true =>
    have safe : Safe p (buildBlockBoundsCfg p) s := by
      clear lt
      induction run with
      | entry h =>
        refine ⟨h.regsWf, rfl, ?_, ?_⟩
        · simp only [h.pc]
          exact (closed p _).1
        · simp [h.frames]
      | next _ he ih => exact safe_step hsys hn ih (.inl he)
      | span _ he ih => exact safe_step hsys hn ih (.inr ⟨_, _, he⟩)
      | units _ _ ih => exact ⟨ih.regs, ih.warm, ih.pc, ih.stack⟩
    exact safe.pc lt

theorem runs_keep {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Runs p sys s) (lt : s.vm.pc < p.numSlots) :
    keep (mask p (buildBlockBoundsCfg p)) s.vm.pc = true := run.nearly.kept hsys lt

/-- **A program whose blocks are pruned never runs an indirect call**: `mask` gives up when the walk meets one. -/
theorem Nearly.callReg {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys) {s : PackedIrState} (run : Nearly p sys s)
    (lt : s.vm.pc < p.numSlots) {r : Sbpf.Reg} (hop : p.getSlot s.vm.pc = .callReg r) (cfg : CfgSummary) : mask p cfg = none := by
  have hk := run.kept hsys lt
  unfold mask at hk ⊢
  cases hw : walk p (2 * p.numSlots + 1) [p.entryPc] (BitSet.empty p.numSlots) with
  | none => rfl
  | some bs =>
    rw [hw] at hk
    exact absurd hop (((walk_spec p bs _ _ _ (BitSet.size_empty _) hw).2.2 _ (bitSet_test_empty _ _) hk).1 r)

theorem runs_callReg {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys) {s : PackedIrState} (run : Runs p sys s)
    (lt : s.vm.pc < p.numSlots) {r : Sbpf.Reg} (hop : p.getSlot s.vm.pc = .callReg r) (cfg : CfgSummary) : mask p cfg = none :=
  run.nearly.callReg hsys lt hop cfg

private theorem leader_mem (p : PackedIrProg) (q : Nat) (lead : p.isLeader q = true) :
    ∀ n pc starts ends a b c, (q < pc + n) →
      (pc ≤ q ∨ q.toUInt32 ∈ starts) →
      q.toUInt32 ∈ (partitionBlocksAndFlagsLoop p n pc starts ends a b c).1 := by
  intro n
  induction n with
  | zero =>
    intro pc starts ends a b c h hi
    exact hi.resolve_left (by omega)
  | succ n ih =>
    intro pc starts ends a b c h hi
    rw [partitionBlocksAndFlagsLoop]
    dsimp only
    split
    · apply ih _ _ _ _ _ _ (by omega)
      simp only [Array.mem_push]
      rcases hi with hq | hm
      · by_cases eq : pc = q
        · exact .inr (.inr (by rw [eq]))
        · exact .inl (by omega)
      · exact .inr (.inl hm)
    · apply ih _ _ _ _ _ _ (by omega)
      rcases hi with hq | hm
      · left
        have ne : pc ≠ q := by intro eq; subst pc; contradiction
        omega
      · exact .inr hm

private theorem directBounds_eq (p : PackedIrProg) :
    ∀ n pc starts ends a b c,
      let r := partitionBlocksAndFlagsLoop p n pc starts ends a b c
      (r.1, r.2.1) = directBoundsLoop p n pc starts ends := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro pc starts ends a b c
    simp only [partitionBlocksAndFlagsLoop, directBoundsLoop]
    split <;> apply ih

#trjitt_verify_axioms directBounds_eq
#trjitt_verify_axioms runs_callReg

/-- Every leader the planner's walk marks starts a block of the plan. -/
theorem kept_direct_emitted {p : PackedIrProg} (small : p.numSlots < 2 ^ 32) {q : Nat}
    (hk0 : keep (mask p (buildBlockBoundsCfg p)) q = true) (lt : q < p.numSlots)
    (lead : (directView p).isLeader q = true) (layout : CfgSummary) :
    ∃ b ∈ (buildMachPlan p layout).blocks.toList, b.startPc.toNat = q := by
  let cfg := buildBlockBoundsCfg (directView p)
  have hm : q.toUInt32 ∈ cfg.blockStart :=
    leader_mem (directView p) _ lead p.numSlots 0 #[] #[] false false false (by omega) (.inl (Nat.zero_le _))
  obtain ⟨k, hk, he⟩ := Array.mem_iff_getElem.mp hm
  have hs : cfg.blockStart[k]!.toNat = q := by
    rw [getElem!_pos cfg.blockStart k hk, he]
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans lt small)]
  obtain ⟨ha, hb, wf⟩ := buildBlockBoundsCfg_blocks_wf (directView p) small
  have hk' : k < cfg.numBlocks := by rw [← ha]; exact hk
  obtain ⟨hl, hu, _⟩ := wf k hk'
  have hk'' : k < min cfg.blockStart.size cfg.blockEnd.size := by rw [ha, hb, Nat.min_self]; exact hk'
  have he : q < cfg.blockEnd[k]!.toNat := hs ▸ hl
  have hsEq : cfg.blockStart = (directBoundsLoop (directView p) p.numSlots 0 #[] #[]).1 :=
    congrArg Prod.fst (directBounds_eq (directView p) p.numSlots 0 #[] #[] false false false)
  have heEq : cfg.blockEnd = (directBoundsLoop (directView p) p.numSlots 0 #[] #[]).2 :=
    congrArg Prod.snd (directBounds_eq (directView p) p.numSlots 0 #[] #[] false false false)
  change cfg.blockEnd[k]!.toNat ≤ p.numSlots at hu
  -- the block at position `k` of the program is somewhere in the layout
  obtain ⟨n1, n2, at_, get, _, all⟩ := BlockOrder.arrange_spec layout.rpoOrder cfg.blockStart cfg.blockEnd (ha.trans hb.symm)
  obtain ⟨j, hj, rfl⟩ := all k hk
  obtain ⟨_, g1, g2⟩ := get j hj
  rw [← g1, hsEq, heEq] at hs
  rw [← g2, hsEq, heEq] at he hu
  rw [hsEq, heEq] at n1 n2
  rw [hsEq] at hj
  exact buildMachPlan_keeps p layout _ hk0 lead j
    (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_eq hj n1.symm, Nat.lt_of_lt_of_eq hj n2.symm⟩) hs he hu

/-- Every leader actually visited from an entry state is in the emitted
    plan, including call targets, returns, fused branches and syscall resumes. -/
theorem Nearly.direct_emitted {p : PackedIrProg} {sys : SyscallHandler}
    (small : p.numSlots < 2 ^ 32) (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Nearly p sys s) (lt : s.vm.pc < p.numSlots)
    (lead : (directView p).isLeader s.vm.pc = true) (layout : CfgSummary) :
    ∃ b ∈ (buildMachPlan p layout).blocks.toList,
      b.startPc.toNat = s.vm.pc :=
  kept_direct_emitted small (run.kept hsys lt) lt lead layout

theorem runs_direct_emitted {p : PackedIrProg} {sys : SyscallHandler}
    (small : p.numSlots < 2 ^ 32) (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Runs p sys s) (lt : s.vm.pc < p.numSlots)
    (lead : (directView p).isLeader s.vm.pc = true) (layout : CfgSummary) :
    ∃ b ∈ (buildMachPlan p layout).blocks.toList,
      b.startPc.toNat = s.vm.pc :=
  run.nearly.direct_emitted small hsys lt lead layout

/-- The callee of a direct call the guest reaches is marked, whether or not the call depth lets the guest enter it. -/
theorem Nearly.callee_keep {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Nearly p sys s) (lt : s.vm.pc < p.numSlots) {t : UInt32} (hop : p.getSlot s.vm.pc = .callImm t)
    (htn : t.toNat < p.numSlots) : keep (mask p (buildBlockBoundsCfg p)) t.toNat = true := by
  refine (closed p (buildBlockBoundsCfg p)).2 _ lt (fun _ => run.kept hsys lt) _ ?_ htn
  rw [hop]
  simp [successors]

theorem runs_emitted {p : PackedIrProg} {sys : SyscallHandler}
    (small : p.numSlots < 2 ^ 32) (hsys : SyscallPcWf sys)
    {s : PackedIrState} (run : Runs p sys s) (lt : s.vm.pc < p.numSlots)
    (lead : p.isLeader s.vm.pc = true) :
    ∃ b ∈ (buildMachPlan p (buildBlockBoundsCfg p)).blocks.toList,
      b.startPc.toNat = s.vm.pc :=
  runs_direct_emitted small hsys run lt (directView_keeps p _ lead) _

#trjitt_verify_axioms runs_direct_emitted

/-- Entry 1 calls 4 and returns to 2. Blocks 0 and 3 are dead. An unreachable callx
    leaves the direct closure unchanged. -/
private def demo (first : UInt8) : MachPlan :=
  let text := ByteArray.mk #[
    first, 0, 0, 0, 0, 0, 0, 0, 0x85, 0x10, 0, 0, 2, 0, 0, 0,
    0x95, 0, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0,
    0xb7, 0, 0, 0, 42, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]
  match verifyAndLiftPacked .v3 {} text 1 with
  | .error _ => default
  | .ok p => buildMachPlan p (buildBlockBoundsCfg p)

theorem direct_call_prunes :
    (demo 0x95).blocks.map (·.startPc) = #[1, 2, 4] ∧
    (demo 0x95).coldOocDescs.map (·.blockId) = #[0, 1, 2] ∧
    (demo 0x95).entryBlockId = 0 := by
  decide +kernel

theorem dead_indirect_prunes :
    (demo 0x8d).blocks.map (·.startPc) = #[1, 2, 4] ∧
    (demo 0x8d).callxTable.size = 6 := by
  decide +kernel

/-- `lddw r0, 5; exit; call 1; exit`, where slot 1 is the second half of the `lddw`. A v3 verifier accepts the
    call, which traps when it runs. It is no block start: the `lddw` goes on to `exit`. -/
private def callIntoWide : MachPlan :=
  let text := ByteArray.mk #[
    0x18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0x95, 0, 0, 0, 0, 0, 0, 0, 0x85, 0x10, 0, 0, 0xfd, 0xff, 0xff, 0xff,
    0x95, 0, 0, 0, 0, 0, 0, 0]
  match verifyAndLiftPacked .v3 {} text 0 with
  | .error _ => default
  | .ok p => buildMachPlan p (buildBlockBoundsCfg p)

theorem wide_not_cut : callIntoWide.blocks.map (fun b => (b.startPc, b.endPc)) = #[(0, 3)] := by
  decide +kernel

#trjitt_verify_axioms wide_not_cut
#trjitt_verify_axioms walk_spec
#trjitt_verify_axioms closed
#trjitt_verify_axioms safe_step
#trjitt_verify_axioms direct_call_prunes
#trjitt_verify_axioms dead_indirect_prunes
#trjitt_verify_axioms runs_keep
#trjitt_verify_axioms runs_emitted

end Trjitt.Backend.Reach
