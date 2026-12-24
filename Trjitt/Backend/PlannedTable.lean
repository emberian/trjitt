import Trjitt.Backend.PlanFlow

/-!
# The planner's table for indirect calls

`tableWf`: every leader has its block, a slot inside a block goes to the shared stepper, and the second slot of an `lddw` is no target.
-/

namespace Trjitt.Backend.PlannedIr

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs

/-! ## 1. Every leader has a block -/

theorem toUInt32_small {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The partition scan records every leader it passes. -/
theorem bounds_mem (hot : PackedIrProg) {q : Nat} (hq : hot.isLeader q = true) : ∀ (n pc : Nat) (starts ends : Array UInt32),
    q < pc + n → (pc ≤ q ∨ q.toUInt32 ∈ starts) → q.toUInt32 ∈ (directBoundsLoop hot n pc starts ends).1
  | 0, pc, starts, ends, h, hi => hi.resolve_left (by omega)
  | n + 1, pc, starts, ends, h, hi => by
    rw [directBoundsLoop]
    split
    · refine bounds_mem hot hq n _ _ _ (by omega) ?_
      rcases hi with hi | hi
      · by_cases e : pc = q
        · subst e; exact .inr (Array.mem_push_self)
        · exact .inl (by omega)
      · exact .inr (Array.mem_push_of_mem _ hi)
    · rename_i hl
      refine bounds_mem hot hq n _ _ _ (by omega) (hi.imp_left fun hi => ?_)
      have : pc ≠ q := fun e => hl (e ▸ hq)
      omega

/-- **Every leader the liveness mask keeps starts a block.** -/
theorem leader_block (ir : PackedIrProg) (cfg : CfgSummary) (hn : ir.numSlots < 2 ^ 32) {pc : Nat} (hpc : pc < ir.numSlots)
    (hl : Reach.hotLeader ir pc) (hk : Reach.keep (Reach.mask ir cfg) pc = true) :
    ∃ i, i < (buildMachPlan ir cfg).blocks.size ∧ (buildMachPlan ir cfg).blocks[i]!.startPc.toNat = pc := by
  have S : Scan (Reach.directView ir) ir.numSlots (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1
      (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2 :=
    scan_loop (Reach.directView ir) hn ir.numSlots 0 #[] #[] (Nat.zero_add _)
      ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.succ_ne_zero _)⟩
  have hm : pc.toUInt32 ∈ (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1 :=
    bounds_mem (Reach.directView ir) hl ir.numSlots 0 #[] #[] (by omega) (.inl (Nat.zero_le _))
  obtain ⟨k, hk1, he⟩ := Array.mem_iff_getElem.mp hm
  have hs : (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1[k]!.toNat = pc := by
    rw [getElem!_pos _ k hk1, he]; exact toUInt32_small (by omega)
  have hb : pc < (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2[k]!.toNat ∧
      (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).2[k]!.toNat ≤ ir.numSlots := by
    by_cases h1 : k + 1 < (directBoundsLoop (Reach.directView ir) ir.numSlots 0 #[] #[]).1.size
    · obtain ⟨m1, m2, -⟩ := S.mid k h1
      have := (S.below (k + 1) h1).1
      rw [m1, ← hs]; exact ⟨m2, Nat.le_of_lt this⟩
    · rw [(S.last k (by omega)).1]; exact ⟨hpc, Nat.le_refl _⟩
  -- the layout has this block at some position `j`
  obtain ⟨n1, n2, at_, get, _, all⟩ := BlockOrder.arrange_spec cfg.rpoOrder _ _ S.size
  obtain ⟨j, hj, rfl⟩ := all k hk1
  obtain ⟨_, g1, g2⟩ := get j hj
  have e := directBounds_eq ir cfg
  rw [← g1, ← e.1] at hs
  rw [← g2, ← e.2] at hb
  rw [← e.1] at n1
  rw [← e.2] at n2
  obtain ⟨b, hb1, hb2⟩ := buildMachPlan_keeps ir cfg pc hk hl j (by omega) hs hb.1 hb.2
  obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb1)
  exact ⟨i, hi, by rw [getElem!_pos _ i hi, e]; exact hb2⟩

/-! ## 2. The two passes that fill the table -/

/-- Blocks start at different slots, so there are no more of them than slots. -/
theorem planned_index_le (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 32) :
    (buildMachPlan ir cfg).blocks.size ≤ ir.numSlots :=
  buildMachPlan_blocks_le ir cfg hn fun b hb => by
    have h := (buildMachPlan_wf ir cfg hir hn).blocks_cov b hb
    omega

theorem set_same (t : Array CallxEntryKind) {i : Nat} (v : CallxEntryKind) (h : i < t.size) : (t.set! i v)[i]! = v :=
  getElem_bang_set_bang_self _ _ _ h

theorem set_other (t : Array CallxEntryKind) {i j : Nat} (v : CallxEntryKind) (h : i ≠ j) : (t.set! i v)[j]! = t[j]! :=
  getElem_bang_set_bang_ne _ _ _ _ h

/-- The pass over the blocks, for any function with its two equations: slot `pc` holds the block that starts there. -/
theorem seed_spec (ir : PackedIrProg) (bs : Array MachBlock) (f : Nat → Nat → Array CallxEntryKind → Array CallxEntryKind)
    (h0 : ∀ bi t, f 0 bi t = t)
    (hs : ∀ rem bi t, f (rem + 1) bi t = f rem (bi + 1)
      (if decide (bs[bi]!.startPc.toNat < ir.numSlots) && ir.isLeader bs[bi]!.startPc.toNat && !(ir.getSlot bs[bi]!.startPc.toNat == .empty) then
        t.set! bs[bi]!.startPc.toNat (if bi.toUInt32 == 0xFFFFFFFF then .invalidTarget else .directLeader bi.toUInt32) else t))
    (inj : ∀ i j, i < bs.size → j < bs.size → bs[i]!.startPc.toNat = bs[j]!.startPc.toNat → i = j) (hb : bs.size < 2 ^ 32 - 1) :
    ∀ (rem bi : Nat) (t : Array CallxEntryKind), bi + rem = bs.size → t.size = ir.numSlots →
      (f rem bi t).size = ir.numSlots ∧
      (∀ i, bi ≤ i → i < bs.size → bs[i]!.startPc.toNat < ir.numSlots → ir.isLeader bs[i]!.startPc.toNat = true →
        (ir.getSlot bs[i]!.startPc.toNat == .empty) = false → (f rem bi t)[bs[i]!.startPc.toNat]! = .directLeader i.toUInt32) ∧
      ∀ pc, ((∀ i, bi ≤ i → i < bs.size → bs[i]!.startPc.toNat ≠ pc) ∨ (ir.getSlot pc == .empty) = true) → (f rem bi t)[pc]! = t[pc]!
  | 0, bi, t, he, ht => by
    rw [h0]; exact ⟨ht, fun i h1 h2 => by omega, fun _ _ => rfl⟩
  | rem + 1, bi, t, he, ht => by
    rw [hs]
    generalize hc : (decide (bs[bi]!.startPc.toNat < ir.numSlots) && ir.isLeader bs[bi]!.startPc.toNat && !(ir.getSlot bs[bi]!.startPc.toNat == .empty)) = c
    have hbi : (bi.toUInt32 == 0xFFFFFFFF) = false := by
      refine beq_eq_false_iff_ne.mpr fun e => ?_
      have := congrArg UInt32.toNat e
      rw [toUInt32_small (by omega)] at this
      change bi = 4294967295 at this
      omega
    rw [hbi]
    obtain ⟨s1, s2, s3⟩ := seed_spec ir bs f h0 hs inj hb rem (bi + 1)
      (if c then t.set! bs[bi]!.startPc.toNat (if false = true then .invalidTarget else .directLeader bi.toUInt32) else t)
      (by omega) (by split <;> simp [ht])
    refine ⟨s1, fun i h1 h2 h3 h4 h5 => ?_, fun pc h => ?_⟩
    · by_cases e : i = bi
      · subst e
        rw [s3 _ (.inl fun j g1 g2 g3 => by have := inj j i g2 h2 g3; omega)]
        have : c = true := by rw [← hc, h4, h5]; simp [h3]
        subst this
        simp only [↓reduceIte, Bool.false_eq_true]
        exact set_same _ _ (by omega)
      · exact s2 i (by omega) h2 h3 h4 h5
    · rw [s3 pc (h.imp_left fun h i g1 g2 => h i (by omega) g2)]
      split
      · rename_i hct
        rw [hct] at hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        refine set_other _ _ fun e => ?_
        rcases h with h | h
        · exact h bi (Nat.le_refl _) (by omega) e
        · rw [← e, hc.2] at h; cases h
      · rfl

/-- The pass over the slots between leaders, for any function with its two equations. -/
theorem fill_spec (ir : PackedIrProg) (f : Nat → Nat → Array CallxEntryKind → Array CallxEntryKind) (h0 : ∀ nx t, f 0 nx t = t)
    (hs : ∀ pc nx t, f (pc + 1) nx t = if ir.isLeader pc then f pc pc t else
      if !(ir.getSlot pc == .empty) then f pc nx (t.set! pc (.coldMidBlock pc.toUInt32 nx.toUInt32)) else f pc nx t) :
    ∀ (n nx : Nat) (t : Array CallxEntryKind), n ≤ t.size → (f n nx t).size = t.size ∧
      (∀ pc, pc < n → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false →
        ∃ nx', (f n nx t)[pc]! = .coldMidBlock pc.toUInt32 nx') ∧
      ∀ pc, (n ≤ pc ∨ ir.isLeader pc = true ∨ (ir.getSlot pc == .empty) = true) → (f n nx t)[pc]! = t[pc]!
  | 0, nx, t, _ => by rw [h0]; exact ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
  | n + 1, nx, t, hle => by
    rw [hs]
    cases hl : ir.isLeader n with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨s1, s2, s3⟩ := fill_spec ir f h0 hs n n t (by omega)
      refine ⟨s1, fun pc h1 h2 h3 => s2 pc (Nat.lt_of_le_of_ne (by omega) fun e => ?_) h2 h3, fun pc h => s3 pc ?_⟩
      · rw [e, hl] at h2; cases h2
      · exact h.imp_left (by omega)
    | false =>
      cases he : ir.getSlot n == .empty with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        obtain ⟨s1, s2, s3⟩ := fill_spec ir f h0 hs n nx t (by omega)
        refine ⟨s1, fun pc h1 h2 h3 => s2 pc (Nat.lt_of_le_of_ne (by omega) fun e => ?_) h2 h3, fun pc h => s3 pc (h.imp_left (by omega))⟩
        rw [e, he] at h3; cases h3
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        obtain ⟨s1, s2, s3⟩ := fill_spec ir f h0 hs n nx (t.set! n (.coldMidBlock n.toUInt32 nx.toUInt32)) (by simp; omega)
        refine ⟨by rw [s1]; simp, fun pc h1 h2 h3 => ?_, fun pc h => ?_⟩
        · by_cases e : pc = n
          · subst e; exact ⟨_, (s3 pc (.inl (Nat.le_refl _))).trans (set_same _ _ (by omega))⟩
          · exact s2 pc (by omega) h2 h3
        · rw [s3 pc (h.imp_left (by omega))]
          refine set_other _ _ fun e => ?_
          subst e
          rcases h with h | h | h
          · omega
          · rw [hl] at h; cases h
          · rw [he] at h; cases h

/-- The planner's table, slot by slot. -/
structure TableWf (ir : PackedIrProg) (plan : MachPlan) : Prop where
  size     : plan.callxTable.size = ir.numSlots
  interior : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∃ nx, plan.callxTable[pc]! = .coldMidBlock pc.toUInt32 nx
  empty    : ∀ pc, pc < ir.numSlots → (ir.getSlot pc == .empty) = true → plan.callxTable[pc]! = .invalidTarget
  leader   : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc ∧ plan.callxTable[pc]! = .directLeader i.toUInt32

/-- **The table of a planned program**, when every leader is an operation and the walk from the entry met an indirect call. -/
theorem tableWf (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 31) (hcr : cfg.hasCallReg = true)
    (leads : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → (ir.getSlot pc == .empty) = false)
    (live : Reach.mask ir cfg = none) : TableWf ir (buildMachPlan ir cfg) := by
  have h0 : 0 < ir.numSlots := by have := hir.entryLt; omega
  have hn32 : ir.numSlots < 2 ^ 32 := by omega
  have hbs := planned_index_le ir cfg hir hn32
  have T : (buildMachPlan ir cfg).callxTable.size = ir.numSlots ∧
      (∀ i, i < (buildMachPlan ir cfg).blocks.size → ir.isLeader (buildMachPlan ir cfg).blocks[i]!.startPc.toNat = true →
        (ir.getSlot (buildMachPlan ir cfg).blocks[i]!.startPc.toNat == .empty) = false →
        (buildMachPlan ir cfg).callxTable[(buildMachPlan ir cfg).blocks[i]!.startPc.toNat]! = .directLeader i.toUInt32) ∧
      (∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false →
        ∃ nx, (buildMachPlan ir cfg).callxTable[pc]! = .coldMidBlock pc.toUInt32 nx) ∧
      ∀ pc, pc < ir.numSlots → (ir.getSlot pc == .empty) = true → (buildMachPlan ir cfg).callxTable[pc]! = .invalidTarget := by
    have hlt : ∀ i, i < (buildMachPlan ir cfg).blocks.size → (buildMachPlan ir cfg).blocks[i]!.startPc.toNat < ir.numSlots := fun i hi => by
      have h := (buildMachPlan_wf ir cfg hir hn32).blocks_cov _ (Array.getElem_mem_toList hi)
      rw [← getElem!_pos _ i hi] at h; omega
    have key : ∃ (f g : Nat → Nat → Array CallxEntryKind → Array CallxEntryKind),
        (∀ bi t, f 0 bi t = t) ∧
        (∀ rem bi t, f (rem + 1) bi t = f rem (bi + 1)
          (if decide ((buildMachPlan ir cfg).blocks[bi]!.startPc.toNat < ir.numSlots) && ir.isLeader (buildMachPlan ir cfg).blocks[bi]!.startPc.toNat &&
              !(ir.getSlot (buildMachPlan ir cfg).blocks[bi]!.startPc.toNat == .empty) then
            t.set! (buildMachPlan ir cfg).blocks[bi]!.startPc.toNat (if bi.toUInt32 == 0xFFFFFFFF then .invalidTarget else .directLeader bi.toUInt32) else t)) ∧
        (∀ nx t, g 0 nx t = t) ∧
        (∀ pc nx t, g (pc + 1) nx t = if ir.isLeader pc then g pc pc t else
          if !(ir.getSlot pc == .empty) then g pc nx (t.set! pc (.coldMidBlock pc.toUInt32 nx.toUInt32)) else g pc nx t) ∧
        (buildMachPlan ir cfg).callxTable = if cfg.hasCallReg then (if ir.numSlots == 0 then #[] else
          g ir.numSlots ir.numSlots (f (buildMachPlan ir cfg).blocks.size 0 (Array.replicate ir.numSlots .invalidTarget))) else #[] :=
      ⟨_, _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    obtain ⟨f, g, f0, fs, g0, gs, e⟩ := key
    rw [hcr] at e
    simp only [↓reduceIte, beq_iff_eq, Nat.ne_of_gt h0] at e
    obtain ⟨a1, a2, a3⟩ := seed_spec ir _ f f0 fs
      (fun i j hi hj h => buildMachPlan_startPc_inj ir cfg hn32 hi hj (UInt32.toNat_inj.mp h)) (by omega)
      (buildMachPlan ir cfg).blocks.size 0 (Array.replicate ir.numSlots .invalidTarget) (by omega) (by simp)
    obtain ⟨b1, b2, b3⟩ := fill_spec ir g g0 gs ir.numSlots ir.numSlots _ (Nat.le_of_eq a1.symm)
    rw [← e] at b1 b2 b3
    refine ⟨b1.trans a1, fun i hi hl he => ?_, b2, fun pc hpc he => ?_⟩
    · rw [b3 _ (.inr (.inl hl))]; exact a2 i (Nat.zero_le _) hi (hlt i hi) hl he
    · rw [b3 _ (.inr (.inr he)), a3 _ (.inr he), getElem!_pos _ pc (by simpa using hpc), Array.getElem_replicate]
  obtain ⟨t1, t2, t3, t4⟩ := T
  refine ⟨t1, t3, t4, fun pc hpc hl => ?_⟩
  obtain ⟨i, hi, hs⟩ := leader_block ir cfg hn32 hpc (Reach.directView_keeps ir pc hl) (by rw [live]; rfl)
  exact ⟨i, hi, hs, by rw [← hs, t2 i hi (by rw [hs]; exact hl) (by rw [hs]; exact leads pc hpc hl)]⟩

#trjitt_verify_axioms leader_block
#trjitt_verify_axioms tableWf

end Trjitt.Backend.PlannedIr
