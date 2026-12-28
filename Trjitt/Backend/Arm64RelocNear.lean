import Trjitt.Backend.Arm64DriverTargets
import Trjitt.Backend.Arm64DriverLayout

/-!
# The driver's estimate of a block

The driver emits a `TBZ` where the prefix sums of `partitionIslands` differ by less than 8192 words. Each block counts there with
`measureBlockWords` for far branches, and 24 more. Here: the words a block really emits stay below that by 8 (`block_words`: a way into the next
block behind its checks takes at most 16), so blocks `lo` to `hi` of one island span at most the difference of the sums, less 8 words (`span_le`).
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64Emit.IdxRange.mk Trjitt.Backend.Arm64Emit.IdxRange from Trjitt.Backend.Arm64Emit
open_private Trjitt.Backend.WindowEdges.fill from Trjitt.Backend.WindowEdges
open Trjitt.Backend.WindowEdges (candidate eligible small widen)

/-! ## Slots -/

theorem bcond_far (n : Bool) : measureBcondWords n ≤ measureBcondWords false := by cases n <;> decide

theorem immJcc_far (w : Bool) (c : JmpCond) (i : Int32) (n : Bool) : measureImmJcc w c i n ≤ measureImmJcc w c i false := by
  have := bcond_far n; unfold measureImmJcc; omega

theorem and_far (w m : Bool) (c : JmpCond) (i j : Int32) (n : Bool) : measureFusedAndTest w m c i j n ≤ measureFusedAndTest w m c i j false := by
  have := bcond_far n; unfold measureFusedAndTest; omega

theorem pubkey_far (x y p q r t : UInt8) (i j : UInt32) (n : Bool) :
    measureMacroWords .pubkeyEqBranch x y p q r t i j n ≤ measureMacroWords .pubkeyEqBranch x y p q r t i j false := by
  have := bcond_far n
  unfold measureMacroWords
  dsimp only
  (repeat' split) <;> omega

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-- A slot is longest when its branch is far. -/
theorem slot_far (isl : UInt32) (bi : Nat) (t : TrapTargets) (mc? : Option UInt32 := none) (pc : Nat) (op : IrOpView) :
    measureOpWords (slotEnv ir plan isl bi t mc?) pc op ≤ measureOpWords (baseEnv ir plan) pc op := by
  cases op
  case jcc64Imm => exact immJcc_far _ _ _ _
  case jcc32Imm => exact immJcc_far _ _ _ _
  case jcc64Reg => exact Nat.add_le_add_left (bcond_far _) _
  case jcc32Reg => exact Nat.add_le_add_left (bcond_far _) _
  case callImm targetPc =>
    unfold measureOpWords
    dsimp only [slotEnv, baseEnv]
    rcases Bool.eq_false_or_eq_true (decide (targetPc.toNat ≥ ir.numSlots) || ir.getSlot targetPc.toNat == IrOpView.empty) with hv | hv
    · simp only [hv, ↓reduceIte, Nat.le_refl]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      cases mc? with
      | none => exact Nat.le_refl _
      | some _ =>
        show measureCallDepthCheckWords plan.cfg + 3 ≤ measureCallPushWords plan.version plan.cfg + 2
        unfold measureCallPushWords measureCallFrameWords
        dsimp only
        omega
  case fusedCmpBranch =>
    unfold measureOpWords
    dsimp only
    split
    · exact bcond_far _
    split
    · exact and_far _ _ _ _ _ _
    · exact Nat.add_le_add_left (immJcc_far _ _ _ _) _
  case macroOp k s x y p q r t i j =>
    cases k
    case pubkeyEqBranch => exact pubkey_far x y p q r t i j _
    all_goals exact Nat.le_refl _
  all_goals exact Nat.le_refl _

theorem slots_words (isl : UInt32) (bi stop : Nat) : ∀ (n k : Nat) (t : SlotSt),
    (loop (slotNext ir plan isl bi stop) k n t).buf.bytes.size ≤ t.buf.bytes.size + 4 * measureSlotRangeWords ir (baseEnv ir plan) t.pc stop := by
  intro n
  induction n with
  | zero => exact fun _ _ => Nat.le_add_right _ _
  | succ n ih =>
    intro k t
    refine Nat.le_trans (ih (k + 1) _) ?_
    unfold slotNext
    split
    · rename_i h
      rw [measureSlotRangeWords.eq_def ir (baseEnv ir plan) t.pc stop, dite_eq_left h]
      dsimp only
      rw [show fixedFrame4K (baseEnv ir plan).ver (baseEnv ir plan).cfg = fixedFrame4K plan.version plan.cfg from rfl]
      cases selectPair64 ir (fixedFrame4K plan.version plan.cfg) t.pc stop (ir.getSlot t.pc) with
      | some p => dsimp only; rw [emitArm64Word_size]; omega
      | none =>
        dsimp only
        have := slot_far ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1
          (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).1 t.pc (ir.getSlot t.pc)
        rw [emitOpToBuf_size]; omega
    · exact Nat.le_refl _

/-! ## Window checks -/

theorem small_span {g : WindowGuardPlan} {limit : UInt32} (h : small g limit = true) : g.span.toNat ≤ limit.toNat := by
  unfold small at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact UInt32.le_iff_toNat_le.mp h.2

theorem widen_words {a b : WindowGuardPlan} (h1 : small a = true) (h2 : small (widen a b) = true) :
    measureArm64IndexedWinGuardWords (widen a b) true = measureArm64IndexedWinGuardWords a true := by
  have s1 : a.span.toNat ≤ 256 := small_span h1
  have s2 : (widen a b).span.toNat ≤ 256 := small_span h2
  unfold measureArm64IndexedWinGuardWords measureArm64SubSpanWords
  dsimp only
  rw [ite_eq_left (show (widen a b).span.toNat < 4096 by omega), ite_eq_left (show a.span.toNat < 4096 by omega)]
  rfl

/-- The checks an edge widens take as many words as before. -/
theorem edge_words {p c : MachBlock} {req k : SliceKind} (e : EmitEnv) (he : e.useIndexedWin = true) (h : WindowEdges.edge? ir p c req = some k) :
    measureSliceGuardWords e k = measureSliceGuardWords e (WindowEdges.firstKind p) := by
  have key : p.slices.size = 2 ∧ k = candidate p.slices[0]!.kind req ∧ eligible p.slices[0]!.kind = true ∧ eligible k = true := by
    simp only [WindowEdges.edge?, guard, pure, bind, Option.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    rename_i h₁ h₂ h₃
    split at h₁ <;> try cases h₁
    split at h₂ <;> try cases h₂
    split at h₃ <;> try cases h₃
    grind
  clear h
  obtain ⟨h1, rfl, e1, e2⟩ := key
  unfold WindowEdges.firstKind
  rw [show p.slices.isEmpty = false by simp [Array.isEmpty, h1]]
  simp only [Bool.false_eq_true, ite_false]
  generalize p.slices[0]!.kind = a at *
  cases a <;> cases req <;> simp only [candidate, eligible, Bool.and_eq_true, Bool.false_eq_true] at e1 e2
  · simp only [candidate, measureSliceGuardWords, he, ite_true]
    exact widen_words e1 e2
  · simp only [candidate, measureSliceGuardWords, he, ite_true]
    rw [widen_words e1.1.1 e2.1.1, widen_words e1.1.2 e2.1.2]

theorem fill_words (e : EmitEnv) (he : e.useIndexedWin = true) (bs : Array MachBlock) : ∀ (n : Nat) (out : Array WindowEdges.Entry), out.size = bs.size → n ≤ bs.size →
    (∀ i, n ≤ i → i < bs.size → measureSliceGuardWords e out[i]!.kind = measureSliceGuardWords e (WindowEdges.firstKind bs[i]!)) →
    ∀ i, i < bs.size → measureSliceGuardWords e (fill ir bs n out)[i]!.kind = measureSliceGuardWords e (WindowEdges.firstKind bs[i]!) := by
  intro n
  induction n with
  | zero => intro out _ _ h i hi; exact h i (Nat.zero_le _) hi
  | succ n ih =>
    intro out hs hn h
    rw [fill]
    refine ih _ (by simp [hs]) (by omega) (fun i h1 h2 => ?_)
    by_cases e' : n = i
    · subst e'
      rw [getElem_bang_set_bang_self _ _ _ (by omega)]
      split
      · cases hk : WindowEdges.edge? ir bs[n]! bs[n+1]! out[n+1]!.kind with
        | none => rfl
        | some k => exact edge_words ir e he hk
      · rfl
    · rw [getElem_bang_set_bang_ne _ _ _ _ e']
      exact h i (by omega) h2

theorem plan_words (e : EmitEnv) (he : e.useIndexedWin = true) {i : Nat} (hi : i < plan.blocks.size) :
    measureSliceGuardWords e (WindowEdges.plan ir plan.blocks)[i]!.kind = measureSliceGuardWords e (WindowEdges.firstKind plan.blocks[i]!) :=
  fill_words ir e he plan.blocks _ _ (Array.size_replicate ..) (Nat.le_refl _) (fun i h1 h2 => by omega) i hi

theorem guards_words (d : UInt32) (l : List WindowGuardPlan) : ∀ t : SlotSt, (l.foldl (guardNext d) t).pc = t.pc ∧
    (l.foldl (guardNext d) t).buf.bytes.size = t.buf.bytes.size + 4 * (l.map (measureArm64IndexedWinGuardWords · true)).sum := by
  induction l with
  | nil => exact fun t => ⟨rfl, by simp⟩
  | cons g l ih =>
    intro t
    obtain ⟨h1, h2⟩ := ih (guardNext d t g)
    refine ⟨h1.trans rfl, h2.trans ?_⟩
    show (emitArm64IndexedWinGuard _ _ _ _ _).bytes.size + _ = _
    rw [emitArm64IndexedWinGuard_size, List.map_cons, List.sum_cons]; omega

theorem kind_words (k : SliceKind) : ((guardsOf k).map (measureArm64IndexedWinGuardWords · true)).sum = measureSliceGuardWords (baseEnv ir plan) k := by
  cases k <;> simp [guardsOf, measureSliceGuardWords, baseEnv]

theorem head_words (bi k : Nat) (t : SlotSt) : (sliceHead ir plan bi k t).pc = (sliceAt ir plan bi k).startPc.toNat ∧
    (sliceHead ir plan bi k t).buf.bytes.size = t.buf.bytes.size + 4 * measureSliceGuardWords (baseEnv ir plan) (sliceAt ir plan bi k).kind := by
  cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
  · rw [sliceHead_checks rfl h, ← kind_words]
    exact guards_words _ _ _
  · unfold sliceHead
    dsimp only
    rw [ite_eq_left h, ← kind_words, List.isEmpty_iff.mp h]
    exact ⟨rfl, by simp⟩

/-! ## Blocks -/

/-- A block that shares its windows ends in a conditional branch, and the next block is one of the island. -/
theorem shares_spec {isl : UInt32} {bi k : Nat} (hb : bi < plan.blocks.size) (h : shares ir plan isl bi k = true) : k = 0 ∧ bi + 1 < plan.blocks.size ∧
    nearIn ir plan isl (bi + 1).toUInt32 = true ∧
    WindowEdges.Edge ir plan.blocks[bi]! plan.blocks[bi + 1]! (WindowEdges.plan ir plan.blocks)[bi + 1]!.kind (WindowEdges.plan ir plan.blocks)[bi]!.kind := by
  unfold shares at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := WindowEdges.plan_reuse ir plan.blocks bi hb h.1.2
  exact ⟨h.1.1, h1, h.2, WindowEdges.edge_spec h2⟩

theorem edge_size (b : CodeBuf) (e : EmitEnv) (pc : Nat) (op : IrOpView) (cost child body : UInt32) (hj : WindowEdges.isConditional op = true) :
    (emitSharedEdgeToBuf b e pc op cost child body).bytes.size ≤ b.bytes.size + 64 := by
  have hm : ∀ u : UInt64, measureMovImm64Words u ≤ 4 := fun u => by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega
  have hc : ∀ n, measureBcondWords n ≤ 2 := fun n => by cases n <;> decide
  have hop : measureOpWords e pc op ≤ 7 := by
    cases op <;> simp only [WindowEdges.isConditional, Bool.false_eq_true] at hj
    all_goals
      unfold measureOpWords
      dsimp only
    case jcc64Imm c d o i =>
      have := hc (e.isNearBlock (e.pcToBlockId (jumpPcOf pc o)))
      have h2 : measureCmp64FlagsWords c true i ≤ 5 := by unfold measureCmp64FlagsWords; dsimp only; have := hm (sext32To64 i); (repeat' split) <;> omega
      unfold measureImmJcc; simp only [Bool.false_eq_true, ite_false]; split <;> omega
    case jcc32Imm c d o i =>
      have := hc (e.isNearBlock (e.pcToBlockId (jumpPcOf pc o)))
      have h2 : measureCmp32FlagsWords c true i ≤ 5 := by unfold measureCmp32FlagsWords; dsimp only; have := hm i.toUInt32.toUInt64; (repeat' split) <;> omega
      unfold measureImmJcc; simp only [ite_true]; split <;> omega
    case jcc64Reg c d r o => have := hc (e.isNearBlock (e.pcToBlockId (jumpPcOf pc o))); unfold measureCmp64FlagsWords; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    case jcc32Reg c d r o => have := hc (e.isNearBlock (e.pcToBlockId (jumpPcOf pc o))); unfold measureCmp32FlagsWords; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have := hm cost.toUInt64
  unfold emitSharedEdgeToBuf emitPayToBuf
  dsimp only
  split <;> simp only [emitBToTarget_size, emitArm64Word_size, emitMovImm64ToBuf_size, emitOpToBuf_size] <;> omega

theorem slice_edge (isl : UInt32) {bi k : Nat} (hb : bi < plan.blocks.size) (t : SlotSt) :
    (sliceEdge ir plan isl bi k t).buf.bytes.size ≤ t.buf.bytes.size + if k = 0 then 64 else 0 := by
  unfold sliceEdge
  split
  · rename_i h
    obtain ⟨h0, -, -, E⟩ := shares_spec ir plan hb h
    subst h0
    refine edge_size _ _ _ _ _ _ _ ?_
    have e : (sliceAt ir plan bi 0).endPc = plan.blocks[bi]!.slices[1]!.startPc := E.meets
    rw [e]; exact E.branch
  · omega

theorem slice_words (isl : UInt32) {bi k : Nat} (hb : bi < plan.blocks.size) (hk : k < plan.blocks[bi]!.slices.size) (t : SlotSt) :
    (sliceNext ir plan isl bi k t).buf.bytes.size ≤ t.buf.bytes.size + 4 * measureSliceWords ir (baseEnv ir plan) plan.blocks[bi]!.slices[k]! + if k = 0 then 64 else 0 := by
  have h1 := slots_words ir plan isl bi (sliceAt ir plan bi k).endPc.toNat ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 (sliceHead ir plan bi k t)
  obtain ⟨h2, h3⟩ := head_words ir plan bi k t
  rw [h2, h3] at h1
  refine Nat.le_trans (slice_edge ir plan isl hb _) (Nat.add_le_add_right (Nat.le_trans h1 ?_) _)
  unfold measureSliceWords
  have e : (sliceAt ir plan bi k).startPc = plan.blocks[bi]!.slices[k]!.startPc ∧ (sliceAt ir plan bi k).endPc = plan.blocks[bi]!.slices[k]!.endPc ∧
      measureSliceGuardWords (baseEnv ir plan) (sliceAt ir plan bi k).kind = measureSliceGuardWords (baseEnv ir plan) plan.blocks[bi]!.slices[k]!.kind := by
    unfold sliceAt
    by_cases h0 : (k == 0) = true
    · rw [ite_eq_left h0]
      rw [beq_iff_eq] at h0
      subst h0
      refine ⟨rfl, rfl, (plan_words ir plan (baseEnv ir plan) rfl hb).trans ?_⟩
      unfold WindowEdges.firstKind
      rw [show plan.blocks[bi]!.slices.isEmpty = false by simp only [Array.isEmpty, decide_eq_false_iff_not]; omega]
      rfl
    · rw [ite_eq_right h0]; exact ⟨rfl, rfl, rfl⟩
  rw [e.1, e.2.1, e.2.2]; omega

theorem slices_words (isl : UInt32) {bi : Nat} (hb : bi < plan.blocks.size) : ∀ (n k : Nat) (t : SlotSt), k + n = plan.blocks[bi]!.slices.size →
    (loop (sliceNext ir plan isl bi) k n t).buf.bytes.size ≤ t.buf.bytes.size + 4 * measureSlicesWords ir (baseEnv ir plan) (plan.blocks[bi]!.slices.toList.drop k) + if k = 0 then 64 else 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => by simp only [loop]; omega
  | succ n ih =>
    intro k t hk
    refine Nat.le_trans (ih (k + 1) _ (by omega)) ?_
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have h := slice_words ir plan isl hb (show k < plan.blocks[bi]!.slices.size by omega) t
    have hk' : k < plan.blocks[bi]!.slices.toList.length := by rw [Array.length_toList]; omega
    rw [List.drop_eq_getElem_cons hk']
    show _ ≤ _ + 4 * (measureSliceWords _ _ _ + _) + _
    rw [show plan.blocks[bi]!.slices.toList[k] = plan.blocks[bi]!.slices[k]! by
      rw [Array.length_toList] at hk'; simp [hk']]
    omega

/-- **A block emits at most 16 words more than its measure**, the jump at the end of an island included. -/
theorem block_words (isl : UInt32) (stop : Nat) {bi : Nat} (hb : bi < plan.blocks.size) (t : HotSt) :
    (blockNext ir plan isl stop bi t).buf.bytes.size ≤ t.buf.bytes.size + 4 * measureBlockWords ir (baseEnv ir plan) plan.blocks[bi]! true + 64 := by
  have h := slices_words ir plan isl hb (plan.blocks[bi]!.slices.size - 0) 0 (blockHead plan bi t) (by omega)
  have h1 : (blockHead plan bi t).buf.bytes.size = t.buf.bytes.size + 4 * measureBlockHeaderWords plan.blocks[bi]!.blockMaxCu := emitBlockHeaderToBuf_size ..
  have h2 : (blockNext ir plan isl stop bi t).buf.bytes.size ≤ (blockSlots ir plan isl bi t).buf.bytes.size + 4 := by
    show (islandJump _ _ _ _ _).bytes.size ≤ _
    unfold islandJump
    split
    · split <;> rw [emitBToTarget_size] <;> exact Nat.le_refl _
    · omega
  have h3 : (blockSlots ir plan isl bi t).buf.bytes.size ≤ _ := h
  rw [h1, List.drop_zero, ite_eq_left rfl] at h3
  unfold measureBlockWords
  simp only [ite_true]
  omega

/-! ## Islands -/

/-- What block `i` counts for. -/
def est (i : Nat) : Nat := measureBlockWords ir (baseEnv ir plan) plan.blocks[i]! true + 24

/-- The three results of `partitionIslands`: the ids of the islands count up, a block's entry is its island's id, the sums add the estimates. -/
theorem parts_spec (hB : plan.blocks.size < 2 ^ 32) : (parts ir plan).2.1.size = plan.blocks.size ∧
    (∀ i, i < plan.blocks.size → (parts ir plan).2.2[i + 1]! = (parts ir plan).2.2[i]! + est ir plan i) ∧
    ∀ x ∈ (parts ir plan).1.toList, ∀ i, i < plan.blocks.size → (parts ir plan).2.1[i]! = x.islandId → x.startBlk ≤ i ∧ i < x.endBlk := by
  unfold parts partitionIslands
  extract_lets nB
  generalize hz : (forIn (IdxRange.mk 0 nB) _ _ : Id _) = z
  obtain ⟨⟨islands, blk, bounds, start, words, id⟩, e, h0, h1, h2, h3, h4, h5, h6, h7⟩ := forIn_inv (P := fun i (s : Array Arm64Island × Array UInt32 × Array Nat × Nat × Nat × UInt32) =>
      s.2.1.size = i ∧ s.2.2.1.size = i + 1 ∧ (∀ j, j < i → s.2.2.1[j + 1]! = s.2.2.1[j]! + est ir plan j) ∧ s.2.2.2.1 ≤ i ∧ s.2.2.2.2.2.toNat ≤ s.2.2.2.1 ∧
      (∀ j, s.2.2.2.1 ≤ j → j < i → s.2.1[j]! = s.2.2.2.2.2) ∧ (∀ j, j < s.2.2.2.1 → s.2.1[j]!.toNat < s.2.2.2.2.2.toNat) ∧
      ∀ x ∈ s.1.toList, x.islandId.toNat < s.2.2.2.2.2.toNat ∧ ∀ j, j < s.2.2.2.1 → s.2.1[j]! = x.islandId → x.startBlk ≤ j ∧ j < x.endBlk)
    hz (Nat.zero_le _) ⟨rfl, rfl, fun _ h => by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ h => by omega, fun _ h => by exact absurd h (Nat.not_lt_zero _), fun x h => (List.not_mem_nil (show x ∈ [] from h)).elim⟩
    (fun i s _ hi ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨islands, blk, bounds, start, words, id⟩ := s
      dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
      have hi : i < plan.blocks.size := hi
      have pg : ∀ (v : UInt32) (j : Nat), j < i → (blk.push v)[j]! = blk[j]! := fun v j h => push_get v (by omega)
      have pi : ∀ (v : UInt32), (blk.push v)[i]! = v := fun v => by rw [← h0]; simp
      have bg : ∀ (v : Nat) (j : Nat), j ≤ i → (bounds.push v)[j]! = bounds[j]! := fun v j h => by
        simp only [getElem!_def, Array.getElem?_push_lt (show j < bounds.size by omega), Array.getElem?_eq_getElem (show j < bounds.size by omega)]
      have bi : ∀ (v : Nat), (bounds.push v)[i + 1]! = v := fun v => by rw [← h1]; simp
      have hb : ∀ j, j < i + 1 → (bounds.push (bounds[i]! + (measureBlockWords ir (baseEnv ir plan) plan.blocks[i]! true + 24)))[j + 1]! =
          (bounds.push (bounds[i]! + (measureBlockWords ir (baseEnv ir plan) plan.blocks[i]! true + 24)))[j]! + est ir plan j := fun j hj => by
        by_cases e : j = i
        · subst e; rw [bi, bg _ _ (Nat.le_refl _)]; rfl
        · rw [bg _ _ (by omega), bg _ _ (by omega)]; exact h2 j (by omega)
      split
      · rename_i hc
        have hs : start < i := by simp at hc; exact hc.1
        have en : (id + 1).toNat = id.toNat + 1 := by
          rw [UInt32.toNat_add]; show (id.toNat + 1) % 2 ^ 32 = _; omega
        refine ⟨_, rfl, by simp [h0], by simp [h1], hb, by dsimp only; omega, by dsimp only; rw [en]; omega, fun j a b => ?_, fun j a => ?_, fun x hx => ?_⟩
        · dsimp only at a ⊢
          rw [show j = i by omega]; exact pi _
        · dsimp only at a ⊢
          rw [pg _ _ a, en]
          by_cases e : j < start
          · have := h6 j e; omega
          · rw [h5 j (by omega) a]; omega
        · dsimp only at hx ⊢
          rw [Array.toList_push] at hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨a1, a2⟩ := h7 x hx
            refine ⟨by omega, fun j a b => ?_⟩
            rw [pg _ _ a] at b
            by_cases e : j < start
            · exact a2 j e b
            · rw [h5 j (by omega) a] at b; rw [← b] at a1; omega
          · rw [List.mem_singleton.mp hx]
            refine ⟨by dsimp only; omega, fun j a b => ?_⟩
            dsimp only at b ⊢
            rw [pg _ _ a] at b
            by_cases e : j < start
            · have := h6 j e; rw [b] at this; omega
            · omega
      · refine ⟨_, rfl, by simp [h0], by simp [h1], hb, by dsimp only; omega, h4, fun j a b => ?_, fun j a => ?_, fun x hx => ?_⟩
        · dsimp only at a ⊢
          by_cases e : j = i
          · rw [e]; exact pi _
          · rw [pg _ _ (by omega)]; exact h5 j a (by omega)
        · dsimp only at a ⊢
          rw [pg _ _ (by omega)]; exact h6 j a
        · obtain ⟨a1, a2⟩ := h7 x hx
          refine ⟨a1, fun j a b => a2 j a ?_⟩
          dsimp only at a b
          rwa [pg _ _ (by omega)] at b)
  rw [e]
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
  rw [Id.run_bind, Id.run_pure]
  dsimp only
  have old : ∀ x ∈ islands.toList, ∀ i, i < plan.blocks.size → blk[i]! = x.islandId → x.startBlk ≤ i ∧ i < x.endBlk := fun x hx i hi h => by
    obtain ⟨a1, a2⟩ := h7 x hx
    by_cases e : i < start
    · exact a2 i e h
    · rw [h5 i (by omega) hi] at h; rw [← h] at a1; omega
  split
  · refine ⟨h0, h2, fun x hx i hi h => ?_⟩
    have hx : x ∈ (islands.push ⟨id, start, nB⟩).toList := hx
    rw [Array.toList_push] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact old x hx i hi h
    · rw [List.mem_singleton.mp hx] at h ⊢
      dsimp only at h ⊢
      refine ⟨?_, hi⟩
      by_cases e : i < start
      · have := h6 i e
        rw [show blk[i]! = id from h] at this; omega
      · omega
  · exact ⟨h0, h2, old⟩

/-- **Blocks `lo` to `hi - 1` span less than their sums say**, by 8 words. -/
theorem span_le (hB : plan.blocks.size < 2 ^ 32) (isl : UInt32) (stop : Nat) : ∀ (n lo : Nat) (t : HotSt), lo + (n + 1) ≤ plan.blocks.size →
    (loop (blockNext ir plan isl stop) lo (n + 1) t).buf.bytes.size + 4 * (parts ir plan).2.2[lo]! + 32 ≤ t.buf.bytes.size + 4 * (parts ir plan).2.2[lo + (n + 1)]! := by
  intro n
  induction n with
  | zero =>
    intro lo t h
    have h1 := block_words ir plan isl stop (show lo < plan.blocks.size by omega) t
    have h2 := (parts_spec ir plan hB).2.1 lo (by omega)
    show (blockNext ir plan isl stop lo t).buf.bytes.size + _ + 32 ≤ _ + 4 * (parts ir plan).2.2[lo + 1]!
    rw [h2]; unfold est; omega
  | succ n ih =>
    intro lo t h
    have h1 := block_words ir plan isl stop (show lo < plan.blocks.size by omega) t
    have h2 := (parts_spec ir plan hB).2.1 lo (by omega)
    have h3 := ih (lo + 1) (blockNext ir plan isl stop lo t) (by omega)
    rw [show lo + 1 + (n + 1) = lo + (n + 1 + 1) by omega, h2] at h3
    show (loop (blockNext ir plan isl stop) (lo + 1) (n + 1) (blockNext ir plan isl stop lo t)).buf.bytes.size + _ + 32 ≤ _
    unfold est at h3; omega

end Phases

#trjitt_verify_axioms block_words
#trjitt_verify_axioms parts_spec
#trjitt_verify_axioms span_le

end Trjitt.Backend.Arm64Driver
