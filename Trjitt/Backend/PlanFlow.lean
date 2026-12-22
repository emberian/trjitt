import Trjitt.Backend.MachPlanSliceProofs
import Trjitt.Backend.TargetAdequacy
import Trjitt.Ir.TargetIrWf

/-!
# The blocks of a plan along the control flow

The planner cuts the program at the leaders of `Reach.directView`. `HeadsWf` says that each of them is the
first slot of an operation, on the walk from slot 0. Then every block is a whole number of operations, a
transfer of control ends its block, and every place control goes to is a block start.
-/

namespace Trjitt.Backend.PlanFlow

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.TargetCfgSim

/-- Slots the planner starts a block at. -/
abbrev hotLeader (ir : PackedIrProg) (pc : Nat) : Prop := (Reach.directView ir).isLeader pc = true

/-- **Blocks start at operations.** `bits`: the leader set has a bit for every slot. -/
structure HeadsWf (ir : PackedIrProg) : Prop where
  bits  : (ir.numSlots + 7) / 8 ≤ ir.leaders.bytes.size
  heads : ∀ pc, pc < ir.numSlots → hotLeader ir pc → Strides ir 0 pc

/-! ## 1. What the planner's scan marks -/

theorem foldl_set_mono (l : List Nat) (bs : BitSet) {i : Nat} (h : bs.test i = true) :
    (l.foldl BitSet.set bs).test i = true := by
  induction l generalizing bs with
  | nil => exact h
  | cons a l ih => exact ih _ (BitSet.test_set_mono _ a _ h)

theorem foldl_set_size (l : List Nat) (bs : BitSet) : (l.foldl BitSet.set bs).bytes.size = bs.bytes.size := by
  induction l generalizing bs with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, BitSet.size_set]

theorem foldl_set_mem (l : List Nat) (bs : BitSet) {i : Nat} (hi : i ∈ l) (hs : i / 8 < bs.bytes.size) :
    (l.foldl BitSet.set bs).test i = true := by
  induction l generalizing bs with
  | nil => cases hi
  | cons a l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact foldl_set_mono l _ (BitSet.test_set_self bs _ hs)
    · exact ih _ h (by rw [BitSet.size_set]; exact hs)

theorem markDirect_mono (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {i : Nat}, bs.test i = true →
    (Reach.markDirect p n pc bs).test i = true
  | 0, _, _, _, h => h
  | n + 1, pc, bs, i, h => by
    rw [Reach.markDirect]
    split
    · exact h
    · apply markDirect_mono p n
      split
      · exact foldl_set_mono _ _ (BitSet.test_set_mono _ _ _ h)
      · exact h

/-- The scan from `pc` marks the slot behind every transfer it meets, and where that goes. -/
theorem markDirect_marks (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {q i : Nat}, Strides p pc q →
    q < p.numSlots → q - pc < n → (p.getSlot q).isBlockTerminator = true →
    (i = q + (p.getSlot q).slotStride ∨ i ∈ Reach.starts p q (p.getSlot q)) → i / 8 < bs.bytes.size →
    (Reach.markDirect p n pc bs).test i = true
  | 0, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, pc, bs, q, i, hs, hq, hn, ht, hi, hsz => by
    have hle := hs.le
    rw [Reach.markDirect]
    rw [if_neg (by omega)]
    dsimp only
    cases hs with
    | refl =>
      rw [if_pos ht]
      apply markDirect_mono
      rcases hi with rfl | hi
      · exact foldl_set_mono _ _ (BitSet.test_set_self _ _ hsz)
      · exact foldl_set_mem _ _ hi (by rw [BitSet.size_set]; exact hsz)
    | step hs =>
      have hl := hs.le
      have hp := (p.getSlot pc).slotStride_pos
      refine markDirect_marks p n _ _ hs hq (by omega) ht hi ?_
      split
      · rw [foldl_set_size, BitSet.size_set]; exact hsz
      · exact hsz

theorem HeadsWf.marks {ir : PackedIrProg} (F : HeadsWf ir) {q i : Nat} (hq : Strides ir 0 q) (hlt : q < ir.numSlots)
    (ht : (ir.getSlot q).isBlockTerminator = true)
    (hi : i = q + (ir.getSlot q).slotStride ∨ i ∈ Reach.starts ir q (ir.getSlot q)) (hn : i < ir.numSlots) :
    hotLeader ir i := by
  have hb := F.bits
  exact markDirect_marks ir ir.numSlots 0 _ hq hlt (by omega) ht hi (by rw [BitSet.size_set]; omega)

/-! ## 2. The bounds of a block -/

/-- `[s, e)` runs from one leader to the next, or to the end of the program. -/
structure Bounds (ir : PackedIrProg) (s e : Nat) : Prop where
  lt    : s < e
  le    : e ≤ ir.numSlots
  start : hotLeader ir s
  stop  : e = ir.numSlots ∨ hotLeader ir e
  inner : ∀ q, s < q → q < e → ¬ hotLeader ir q

/-- What the partition scan knows in front of slot `pc`. -/
structure Scan (hot : PackedIrProg) (pc : Nat) (starts ends : Array UInt32) : Prop where
  size  : starts.size = ends.size
  below : ∀ k, k < starts.size → starts[k]!.toNat < pc ∧ hot.isLeader starts[k]!.toNat = true
  mid   : ∀ k, k + 1 < starts.size → ends[k]! = starts[k + 1]! ∧ starts[k]!.toNat < starts[k + 1]!.toNat ∧
    ∀ q, starts[k]!.toNat < q → q < starts[k + 1]!.toNat → hot.isLeader q = false
  last  : ∀ k, k + 1 = starts.size → ends[k]!.toNat = hot.numSlots ∧
    ∀ q, starts[k]!.toNat < q → q < pc → hot.isLeader q = false

theorem scan_loop (hot : PackedIrProg) (hsize : hot.numSlots < 2 ^ 32) : ∀ (n pc : Nat) (starts ends : Array UInt32),
    pc + n = hot.numSlots → Scan hot pc starts ends →
    Scan hot hot.numSlots (directBoundsLoop hot n pc starts ends).1 (directBoundsLoop hot n pc starts ends).2
  | 0, pc, starts, ends, hpc, S => by
    have : pc = hot.numSlots := by omega
    subst this; exact S
  | n + 1, pc, starts, ends, hpc, S => by
    unfold directBoundsLoop
    have hpc32 : pc.toUInt32.toNat = pc := toUInt32_small (by omega)
    have hn32 : hot.numSlots.toUInt32.toNat = hot.numSlots := toUInt32_small hsize
    split
    · rename_i hl
      refine scan_loop hot hsize n (pc + 1) _ _ (by omega) ?_
      have hsz' : (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).size = ends.size := by
        split
        · exact array_set_bang_size _ _ _
        · rfl
      refine ⟨by rw [Array.size_push, Array.size_push, hsz', S.size], fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Array.size_push] at hk
        by_cases hks : k < starts.size
        · rw [push_getElem!_lt _ _ hks]
          have := S.below k hks
          exact ⟨by omega, this.2⟩
        · have : k = starts.size := by omega
          rw [this, push_getElem!_eq, hpc32]
          exact ⟨by omega, hl⟩
      · rw [Array.size_push] at hk
        have hpos : starts.size > 0 := by omega
        simp only [hpos, ↓reduceIte]
        have hs1 := S.size
        rw [push_getElem!_lt _ _ (by rw [array_set_bang_size]; omega), push_getElem!_lt _ _ (show k < starts.size by omega)]
        by_cases hks : k + 1 < starts.size
        · rw [getElem_bang_set_bang_ne _ _ _ _ (by omega), push_getElem!_lt _ _ hks]
          exact S.mid k hks
        · have hk1 : k + 1 = starts.size := by omega
          have hk2 : starts.size - 1 = k := by omega
          rw [hk2, getElem_bang_set_bang_self _ _ _ (by omega), hk1, push_getElem!_eq, hpc32]
          exact ⟨rfl, (S.below k (by omega)).1, (S.last k hk1).2⟩
      · rw [Array.size_push] at hk
        have hk1 : k = starts.size := by omega
        have e1 : (starts.push pc.toUInt32)[k]! = pc.toUInt32 := by rw [hk1]; exact push_getElem!_eq _ _
        have e2 : ((if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).push
            hot.numSlots.toUInt32)[k]! = hot.numSlots.toUInt32 := by
          have hk2 : k = (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).size := by
            rw [hsz', ← S.size]; exact hk1
          revert hk2
          generalize (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends) = es
          rintro rfl
          exact push_getElem!_eq _ _
        rw [e1, e2, hpc32]
        exact ⟨hn32, fun q h1 h2 => by omega⟩
    · rename_i hl
      refine scan_loop hot hsize n (pc + 1) _ _ (by omega) ⟨S.size, fun k hk => ?_, S.mid, fun k hk => ?_⟩
      · have := S.below k hk; exact ⟨by omega, this.2⟩
      · obtain ⟨h1, h2⟩ := S.last k hk
        refine ⟨h1, fun q hq1 hq2 => ?_⟩
        by_cases e : q = pc
        · subst e; exact Bool.eq_false_iff.mpr hl
        · exact h2 q hq1 (by omega)
where
  toUInt32_small {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The loop over candidate blocks, with the bounds each block was built from. -/
theorem blocks_from_bounds (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) (P : MachBlock → Prop)
    (hP : ∀ i bid oocs faults d, i < cfg.blockStart.size →
      P (buildOneMachBlock ir cfg i bid cfg.blockStart[i]! cfg.blockEnd[i]! oocs faults d).1) :
    ∀ rem i blks oocs faults d, (∀ b ∈ blks.toList, P b) →
      ∀ b ∈ (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1.toList, P b
  | 0, _, _, _, _, _, hblks => hblks
  | rem + 1, i, blks, oocs, faults, d, hblks => by
    unfold buildMachBlocksLoop
    split
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      dsimp only
      split
      · apply blocks_from_bounds ir cfg live P hP rem (i + 1)
        intro b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
        rcases hb with hmem | rfl
        · exact hblks b hmem
        · exact hP _ _ _ _ _ hin.1
      · exact blocks_from_bounds ir cfg live P hP rem (i + 1) blks oocs faults d hblks
    · exact hblks

/-- **The bounds of every planned block.** -/
theorem planned_bounds (ir : PackedIrProg) (cfg : CfgSummary) (hsize : ir.numSlots < 2 ^ 32) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, Bounds ir b.startPc.toNat b.endPc.toNat := by
  have S : Scan (Reach.directView ir) ir.numSlots (directBounds (Reach.directView ir) cfg).blockStart
      (directBounds (Reach.directView ir) cfg).blockEnd :=
    scan_loop (Reach.directView ir) hsize ir.numSlots 0 #[] #[] (Nat.zero_add _)
      ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.succ_ne_zero _)⟩
  rw [buildMachPlan_blocks]
  refine blocks_from_bounds _ _ _ (fun b => Bounds ir b.startPc.toNat b.endPc.toNat) (fun i bid oocs faults d hi => ?_) _ _ _ _ _ _
    (fun _ h => by cases h)
  show Bounds ir (directBounds (Reach.directView ir) cfg).blockStart[i]!.toNat
    (directBounds (Reach.directView ir) cfg).blockEnd[i]!.toNat
  obtain ⟨b1, b2⟩ := S.below i hi
  by_cases h1 : i + 1 < (directBounds (Reach.directView ir) cfg).blockStart.size
  · obtain ⟨m1, m2, m3⟩ := S.mid i h1
    obtain ⟨c1, c2⟩ := S.below (i + 1) h1
    rw [m1]
    exact ⟨m2, Nat.le_of_lt c1, b2, .inr c2, fun q h2 h3 => by simp [m3 q h2 h3]⟩
  · obtain ⟨l1, l2⟩ := S.last i (by omega)
    rw [l1]
    exact ⟨b1, Nat.le_refl _, b2, .inl rfl, fun q h2 h3 => by simp [l2 q h2 h3]⟩

/-! ## 3. Blocks and control flow -/

/-- An operation ends inside the program. -/
theorem stride_fits {ver : Version} {n pc : Nat} {op : IrOpView} (h : op.operandOk ver n pc = true) (hpc : pc < n) :
    pc + op.slotStride ≤ n := by
  cases op with
  | lddw => simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  | fusedCmpBranch => simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  | macroOp k sp =>
    simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := h.1.2
    have e : macroSpan sp = (if sp.toNat == 0 then 1 else sp.toNat) := by
      unfold macroSpan
      by_cases h0 : sp = 0
      · subst h0; rfl
      · have : sp.toNat ≠ 0 := fun hc => h0 (UInt8.toNat_inj.mp hc)
        simp [h0, this]
    show pc + (if sp.toNat == 0 then 1 else sp.toNat) ≤ n
    rw [← e]; exact h1
  | _ => exact hpc

/-- Whole operations lead from every operation to the end of the program. -/
theorem strides_end {ir : PackedIrProg} (hop : OperandWf ir) : ∀ (n pc : Nat), ir.numSlots - pc = n →
    pc ≤ ir.numSlots → Strides ir pc ir.numSlots := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pc hn hle
    by_cases h : pc = ir.numSlots
    · subst h; exact .refl _
    · have hlt : pc < ir.numSlots := by omega
      have h1 := stride_fits (hop pc hlt) hlt
      have h2 := (ir.getSlot pc).slotStride_pos
      exact .step (ih (ir.numSlots - (pc + (ir.getSlot pc).slotStride)) (by omega) _ rfl h1)

section Flow

variable {ir : PackedIrProg} {s e : Nat}

theorem Bounds.aligned (B : Bounds ir s e) (F : HeadsWf ir) : Strides ir 0 s :=
  F.heads s (Nat.lt_of_lt_of_le B.lt B.le) B.start

theorem Bounds.aligned_end (B : Bounds ir s e) (F : HeadsWf ir) (hop : OperandWf ir) : Strides ir 0 e := by
  rcases B.stop with rfl | h
  · exact strides_end hop _ 0 rfl (Nat.zero_le _)
  · by_cases he : e = ir.numSlots
    · subst he; exact strides_end hop _ 0 rfl (Nat.zero_le _)
    · have := B.le; exact F.heads e (by omega) h

/-- **A block is a whole number of operations.** -/
theorem Bounds.strides (B : Bounds ir s e) (F : HeadsWf ir) (hop : OperandWf ir) : Strides ir s e :=
  (B.aligned F).tail (B.aligned_end F hop) (Nat.le_of_lt B.lt)

/-- **A transfer of control is the last operation of its block.** -/
theorem Bounds.ends (B : Bounds ir s e) (F : HeadsWf ir) (hop : OperandWf ir) {q : Nat} (hq : Strides ir s q)
    (hlt : q < e) (ht : (ir.getSlot q).isBlockTerminator = true) : q + (ir.getSlot q).slotStride = e := by
  have hq0 := (B.aligned F).trans hq
  have hle : e ≤ ir.numSlots := B.le
  have h1 : q + (ir.getSlot q).slotStride ≤ e := by
    have ha : Strides ir q e := hq.tail (B.strides F hop) (Nat.le_of_lt hlt)
    cases ha with
    | refl => omega
    | step h => exact h.le
  by_cases h : q + (ir.getSlot q).slotStride = e
  · exact h
  · exfalso
    have hp := (ir.getSlot q).slotStride_pos
    have := hq.le
    exact B.inner _ (by omega) (by omega) (F.marks hq0 (by omega) ht (.inl rfl) (by omega))

/-- **Control goes from a block to block starts.** -/
theorem Bounds.lands (B : Bounds ir s e) (F : HeadsWf ir) {q i : Nat} (hq : Strides ir s q) (hlt : q < e)
    (ht : (ir.getSlot q).isBlockTerminator = true) (hi : i ∈ Reach.starts ir q (ir.getSlot q))
    (hn : i < ir.numSlots) : hotLeader ir i :=
  F.marks ((B.aligned F).trans hq) (Nat.lt_of_lt_of_le hlt B.le) ht (.inr hi) hn

end Flow

/-- **A leader the guest reaches has a block.** -/
theorem reached_block {ir : PackedIrProg} {plan : MachPlan} (hC : CanonicalPlanWf packedSemantics ir plan)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys) {st : PackedIrState} (hr : Reach.Runs ir sys st)
    (hlt : st.vm.pc < ir.numSlots) (hl : hotLeader ir st.vm.pc) :
    ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = st.vm.pc := by
  have e := hC.eq_buildBlockBounds
  obtain ⟨b, hb, h1⟩ := Reach.runs_direct_emitted hC.numSlots_lt hsys hr hlt hl
  rw [← e] at hb
  obtain ⟨i, hi, h2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
  exact ⟨i, hi, by rw [getElem!_pos _ i hi, h2]; exact h1⟩

/-! ## 4. `HeadsWf` does not follow from `TargetIrWf` -/

/-- `if r0 = 0 goto 2; lddw r0, 5; exit`. The branch goes to the second slot of the `lddw`. No verified program has
    such a branch, but `TargetIrWf` allows it. -/
def intoWide : PackedIrProg :=
  let ops : List IrOpView := [.jcc64Imm .eq 0 1 0, .lddw 0 5, .empty, .exit]
  { version := .v0, cfg := .forVersion .v0, entryPc := 0, numSlots := 4
    slots := ops.foldl (fun b op => writeU64LE (writeU64LE (b ++ ⟨Array.replicate 16 0⟩) b.size op.encodeSlot.1) (b.size + 8) op.encodeSlot.2) .empty
    leaders := (BitSet.empty 4).set 0
    rawText := ⟨Array.replicate 32 0⟩ }

theorem intoWide_facts : (intoWide.slots.size = 64 ∧ intoWide.rawText.size = 32 ∧ intoWide.isLeader 0 = true) ∧
    operandWfBool intoWide = true ∧
    (intoWide.getSlot 0 = .jcc64Imm .eq 0 1 0 ∧ intoWide.getSlot 1 = .lddw 0 5 ∧ intoWide.getSlot 2 = .empty ∧
      intoWide.getSlot 3 = .exit) := by decide +kernel

theorem intoWide_targetIrWf : TargetIrWf intoWide := by
  obtain ⟨⟨h1, h2, h3⟩, h4, s0, s1, s2, s3⟩ := intoWide_facts
  have hs : ∀ pc, pc < intoWide.numSlots → pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 := fun pc h => by
    have : pc < 4 := h
    omega
  refine { slotsSize := h1, rawSize := h2, entryLt := by decide, entryLead := h3, operands := (operandWfBool_iff _).mp h4,
           frames := fun pc h => ?_, rawOps := fun ⟨pc, r, h, he⟩ => ?_, slots_lt := by decide, noGaps := rfl,
           callDepth_lt := by decide, frameSize_lt := by decide }
  · rcases hs pc h with rfl | rfl | rfl | rfl <;> simp only [s0, s1, s2, s3, FrameOpOk]
  · rcases hs pc h with rfl | rfl | rfl | rfl <;> simp only [s0, s1, s2, s3] at he <;> cases he

/-- The planner cuts the `lddw` in two: the block that holds it ends at slot 2, and the guest goes on at slot 3. -/
theorem intoWide_cut : (buildMachPlan intoWide (FastFrontend.buildBlockBoundsCfg intoWide)).blocks.map
    (fun b => (b.startPc, b.endPc)) = #[(0, 1), (1, 2), (2, 4)] := by decide +kernel

theorem headsWf_not_free : TargetIrWf intoWide ∧ ¬ HeadsWf intoWide := by
  refine ⟨intoWide_targetIrWf, fun F => ?_⟩
  have h := F.heads 2 (by decide) (by decide +kernel)
  obtain ⟨-, -, s0, s1, -, -⟩ := intoWide_facts
  cases h with
  | step h =>
    rw [s0] at h
    cases h with
    | step h =>
      have h : Strides intoWide (1 + (intoWide.getSlot 1).slotStride) 2 := h
      rw [s1] at h
      exact absurd h.le (by decide)

#trjitt_verify_axioms planned_bounds
#trjitt_verify_axioms Bounds.strides
#trjitt_verify_axioms Bounds.ends
#trjitt_verify_axioms Bounds.lands
#trjitt_verify_axioms reached_block
#trjitt_verify_axioms intoWide_cut
#trjitt_verify_axioms headsWf_not_free

end Trjitt.Backend.PlanFlow
