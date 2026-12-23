import Trjitt.Backend.X64PlannerCover
import Trjitt.Backend.MachPlanWindowCover

/-!
# The planner's slice of a pubkey comparison is covered

`planned_pubkey`: the slice the planner makes for `pubkeyEqBranch` passes `sliceB`, if the vector plan has no hint at it and no window check is handed over an edge of its block.
`behind_pubkey`: no certificate is left behind the comparison.
-/

namespace Trjitt.Backend.X64PubkeyCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64Emit
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64PlannerCover

/-! ## The certificate table between two slots -/

section Flow
variable {ir : PackedIrProg} {xmm : X64Xmm.Plan} {blk : MachBlock} {x : Nat}

theorem getD_set_ne {t : Array (List Cert)} {i : Nat} {v : List Cert} (h : i ≠ x) : (t.set! i v).getD x [] = t.getD x [] := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

theorem getD_set_nil {t : Array (List Cert)} {i : Nat} (h : t.getD x [] = []) : (t.set! i []).getD x [] = [] := by
  by_cases e : i = x
  · subst e
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds]
    by_cases hi : i < t.size
    · rw [Array.getElem?_setIfInBounds_self_of_lt hi]; rfl
    · rw [Array.getElem?_eq_none (by simpa using hi)]; rfl
  · rw [getD_set_ne e]; exact h

theorem flowTo_keep {e : Nat} : ∀ (n pc : Nat) (r : List Cert × Array (List Cert)), x < pc ∨ e ≤ x →
    (flowTo ir xmm e n pc r).2.getD x [] = r.2.getD x []
  | 0, _, _, _ => rfl
  | n + 1, pc, (cs, t), h => by
    unfold flowTo
    split
    · rfl
    · have := (ir.getSlot pc).slotStride_pos
      rw [flowTo_keep n _ _ (by omega)]
      exact getD_set_ne (by omega)

/-- A slice writes the table at its own slots. -/
theorem flowSlice_keep {sl : MachSlice} (hlt : sl.startPc.toNat < sl.endPc.toNat) (r : List Cert × Array (List Cert))
    (h : x < sl.startPc.toNat ∨ sl.endPc.toNat ≤ x) : (flowSlice ir xmm blk sl r).2.getD x [] = r.2.getD x [] := by
  have hs := (ir.getSlot sl.startPc.toNat).slotStride_pos
  have g : ∀ (gs : List WindowGuardPlan) (stop : Nat), sl.startPc.toNat < stop → stop ≤ sl.endPc.toNat →
      (flowTo ir xmm sl.endPc.toNat (sl.endPc.toNat - stop + 1) stop
        ((flowTo ir xmm stop (stop - sl.startPc.toNat) (sl.startPc.toNat + (ir.getSlot sl.startPc.toNat).slotStride)
          (flowOp xmm sl.startPc.toNat (ir.getSlot sl.startPc.toNat) (behindGuards (X64Xmm.hint xmm sl.startPc.toNat) gs r.1),
            r.2.set! sl.startPc.toNat r.1)).1.filter (mended (X64Xmm.hint xmm sl.startPc.toNat)),
        (flowTo ir xmm stop (stop - sl.startPc.toNat) (sl.startPc.toNat + (ir.getSlot sl.startPc.toNat).slotStride)
          (flowOp xmm sl.startPc.toNat (ir.getSlot sl.startPc.toNat) (behindGuards (X64Xmm.hint xmm sl.startPc.toNat) gs r.1),
            r.2.set! sl.startPc.toNat r.1)).2)).2.getD x [] = r.2.getD x [] := fun gs stop h1 h2 => by
    rw [flowTo_keep _ _ _ (by omega)]
    dsimp only
    rw [flowTo_keep _ _ _ (by omega)]
    exact getD_set_ne (by omega)
  unfold flowSlice
  dsimp only
  split
  · exact flowTo_keep _ _ _ (by omega)
  · split
    · rw [flowTo_keep _ _ _ (by omega)]; exact getD_set_ne (by omega)
    · refine g _ _ ?_ ?_ <;> split <;> omega
  · exact g _ _ hlt (Nat.le_refl _)

/-- Entered without certificates it claims nothing at its first slot. -/
theorem flowSlice_first {sl : MachSlice} (hlt : sl.startPc.toNat < sl.endPc.toNat) {t : Array (List Cert)} (h : t.getD sl.startPc.toNat [] = []) :
    (flowSlice ir xmm blk sl ([], t)).2.getD sl.startPc.toNat [] = [] := by
  have hs := (ir.getSlot sl.startPc.toNat).slotStride_pos
  unfold flowSlice
  dsimp only
  split
  · unfold flowTo
    rw [ite_eq_right (by omega), flowTo_keep _ _ _ (by omega)]
    exact getD_set_nil h
  · split
    · rw [flowTo_keep _ _ _ (by omega)]; exact getD_set_nil h
    · rw [flowTo_keep _ _ _ (by split <;> omega)]
      dsimp only
      rw [flowTo_keep _ _ _ (by omega)]
      exact getD_set_nil h
  · rw [flowTo_keep _ _ _ (by omega)]
    dsimp only
    rw [flowTo_keep _ _ _ (by omega)]
    exact getD_set_nil h

/-- **Behind a comparison no certificate is left.** -/
theorem flowSlice_pubkey {sl : MachSlice} {g g' : WindowGuardPlan} (hk : sl.kind = .guarded2 g g') {ws ws' r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1) (he : sl.endPc.toNat = sl.startPc.toNat + 16)
    (r : List Cert × Array (List Cert)) : (flowSlice ir xmm blk sl r).1 = [] := by
  have done : ∀ (n pc : Nat) (r : List Cert × Array (List Cert)), sl.endPc.toNat ≤ pc → flowTo ir xmm sl.endPc.toNat n pc r = r
    | 0, _, _, _ => rfl
    | n + 1, pc, (cs, t), h => by unfold flowTo; rw [ite_eq_left h]
  unfold flowSlice
  dsimp only
  rw [hk, hop]
  dsimp only
  rw [done _ _ _ (Nat.le_refl _), done _ _ _ (by rw [he]; exact Nat.le_refl _)]
  rfl

end Flow

/-! ## Over the blocks -/

/-- The slices of a block, in the ranges the walk goes over. -/
theorem chain_ranges {ir : PackedIrProg} {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    Strides ir cur endPc.toNat → ∀ sl ∈ l, cur ≤ sl.startPc.toNat ∧ sl.startPc.toNat < sl.endPc.toNat ∧ sl.endPc.toNat ≤ endPc.toNat ∧
      Strides ir cur sl.startPc.toNat ∧ Strides ir sl.startPc.toNat sl.endPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => intro _ sl h; cases h
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, by omega, by omega, by rw [hstart]; exact .refl _, by rw [hstart, hend]; exact hrun.strides⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by rw [hend]; exact hrun.strides.tail hstr hj') x hx
      exact ⟨by omega, h2, h3, hrun.strides.trans (hend ▸ h4), h5⟩

/-- They follow one another. -/
theorem chain_order {ir : PackedIrProg} {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    Strides ir cur endPc.toNat → l.Pairwise fun a b => a.endPc.toNat ≤ b.startPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => exact fun _ => .nil
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have ht : Strides ir sl.endPc.toNat endPc.toNat := by rw [hend]; exact hrun.strides.tail hstr hj'
    exact List.pairwise_cons.mpr ⟨fun x hx => (chain_ranges hrest ht x hx).1, ih ht⟩

section Planned
variable {ir : PackedIrProg} {cfg : CfgSummary}

/-- What the walk over the blocks needs of block `k` in the emitter's copy of the plan. -/
structure BlockWalk (ir : PackedIrProg) (blk : MachBlock) : Prop where
  bounds : Bounds ir blk.startPc.toNat blk.endPc.toNat
  slices : ∀ sl ∈ blk.slices.toList, blk.startPc.toNat ≤ sl.startPc.toNat ∧ sl.startPc.toNat < sl.endPc.toNat ∧ sl.endPc.toNat ≤ blk.endPc.toNat
  order  : blk.slices.toList.Pairwise fun a b => a.endPc.toNat ≤ b.startPc.toNat

theorem planned_slices {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    (((drvInp (buildMachPlan ir cfg)).block i).slices.toList = [] ∧ ∀ sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList, sl.kind = .plain) ∨
      ((drvInp (buildMachPlan ir cfg)).block i).slices.toList = (buildMachPlan ir cfg).blocks[i]!.slices.toList.map X64Stream.localSlice := by
  rw [ofPlan_block (buildMachPlan ir cfg) i hi]
  generalize (buildMachPlan ir cfg).blocks[i]! = b
  rcases compactSlices_cases b.startPc b.endPc (b.slices.map X64Stream.localSlice) with h | ⟨h, h1, h2, -⟩
  · refine .inr ?_
    show (X64Stream.compactSlices _ _ _).toList = _
    rw [h, Array.toList_map]
  · refine .inl ⟨?_, fun sl hs => ?_⟩
    · show (X64Stream.compactSlices _ _ _).toList = _
      rw [h]
    · have h1 : b.slices.toList.length = 1 := by simpa using h1
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
      have ey : b.slices = #[y] := Array.toList_inj.mp (by rw [hy])
      rw [ey] at hs h2
      obtain rfl : sl = y := by simpa using hs
      have h2 : (X64Stream.localSlice sl).kind = .plain := by simpa using h2
      revert h2
      unfold X64Stream.localSlice
      cases sl.kind <;> first | exact fun _ => rfl | exact fun h => by cases h

theorem planned_walk (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    BlockWalk ir ((drvInp (buildMachPlan ir cfg)).block i) := by
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have P := planned_slices (ir := ir) (cfg := cfg) hi
  rw [ofPlan_block _ i hi] at P ⊢
  generalize (buildMachPlan ir cfg).blocks[i]! = b at *
  refine ⟨B, fun sl hs => ?_, ?_⟩
  case refine_2 =>
    rcases P with ⟨h, -⟩ | h <;> rw [h]
    · exact .nil
    · exact List.pairwise_map.mpr (chain_order S.chain (B.strides F wf.operands))
  rcases P with ⟨h, -⟩ | h <;> rw [h] at hs
  · cases hs
  · obtain ⟨sl', hs', rfl⟩ := List.mem_map.mp hs
    obtain ⟨h1, h2, h3, -, -⟩ := chain_ranges S.chain (B.strides F wf.operands) sl' hs'
    exact ⟨h1, h2, h3⟩

/-- The walk over one block: what it does to the table at `x` and to the certificates it carries. -/
theorem flowBlock_at {inp : X64Stream.Input} {xmm : X64Xmm.Plan} {edges : Array WindowEdges.Entry} {i x : Nat} (W : BlockWalk ir (inp.block i))
    (hx : ¬ ((inp.block i).startPc.toNat < x ∧ x < (inp.block i).endPc.toNat)) (r : List Cert × Nat × Array (List Cert)) (h0 : r.2.2.getD x [] = [])
    (h1 : r.2.1 = x → r.1 = []) : (flowBlock ir inp xmm edges r i).2.2.getD x [] = [] ∧
      (flowBlock ir inp xmm edges r i).2.1 = (inp.block i).endPc.toNat := by
  refine ⟨?_, rfl⟩
  have hlt := W.bounds.lt
  -- the certificates at the door
  have door : ∀ (m : UInt16), (inp.block i).startPc.toNat = x → (if r.2.1 == (inp.block i).startPc.toNat then r.1.filter (fun c => match c with
      | .win y .. => X64ColdRepair.cleared m [7, 8, 9, 10, 11, 12] (X64XmmProofs.xreg y)
      | .slot .. => false) else []) = [] := fun m e => by
    split
    · rename_i h; rw [h1 ((beq_iff_eq.mp h).trans e)]; rfl
    · rfl
  unfold flowBlock
  dsimp only
  generalize hd : (if r.2.1 == (inp.block i).startPc.toNat then _ else []) = cs at door ⊢
  have door : (inp.block i).startPc.toNat = x → cs = [] := fun e => by rw [← hd]; exact door _ e
  split
  · -- no slices: one walk
    by_cases e : (inp.block i).startPc.toNat = x
    · rw [door e]
      unfold flowTo
      rw [ite_eq_right (by omega), flowTo_keep _ _ _ (by left; have := (ir.getSlot (inp.block i).startPc.toNat).slotStride_pos; omega)]
      rw [← e] at h0 ⊢
      exact getD_set_nil h0
    · rw [flowTo_keep _ _ _ (by omega)]; exact h0
  · rw [← Array.foldl_toList]
    generalize hkd : (if edges[i]!.reuseNext then edges[i]!.kind else WindowEdges.firstKind (inp.block i)) = kind
    have key : ∀ (l : List MachSlice), (∀ sl ∈ l, sl ∈ (inp.block i).slices.toList) → l.Pairwise (fun a b => a.endPc.toNat ≤ b.startPc.toNat) →
        ∀ (r : List Cert × Array (List Cert)), r.2.getD x [] = [] →
        ((inp.block i).startPc.toNat = x → r.1 = [] ∨ ∀ sl ∈ l, x < sl.startPc.toNat) →
        (l.foldl (fun r sl => flowSlice ir xmm (inp.block i) (if sl.startPc == (inp.block i).startPc then { sl with kind } else sl) r) r).2.getD x [] = [] := by
      intro l
      induction l with
      | nil => exact fun _ _ _ h _ => h
      | cons sl l ih =>
        intro hm ho r hr hc
        obtain ⟨o1, o2⟩ := List.pairwise_cons.mp ho
        obtain ⟨w1, w2, w3⟩ := W.slices sl (hm sl List.mem_cons_self)
        rw [List.foldl_cons]
        obtain ⟨sl', hsl', e1, e2⟩ : ∃ sl', sl' = (if sl.startPc == (inp.block i).startPc then { sl with kind } else sl) ∧
            sl'.startPc = sl.startPc ∧ sl'.endPc = sl.endPc := by split <;> exact ⟨_, rfl, rfl, rfl⟩
        rw [← hsl']
        refine ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) o2 _ ?_ fun e => .inr fun y hy => by have := o1 y hy; omega
        by_cases hx' : sl.startPc.toNat = x
        · have hr1 : r.1 = [] := (hc (by omega)).resolve_right fun h => by have := h sl List.mem_cons_self; omega
          obtain ⟨c, t⟩ := r
          obtain rfl : c = [] := hr1
          rw [← hx', ← e1] at hr ⊢
          exact flowSlice_first (by rw [e1, e2]; exact w2) hr
        · rw [flowSlice_keep (by rw [e1, e2]; exact w2) _ (by rw [e1, e2]; omega)]; exact hr
    exact key _ (fun _ h => h) W.order (cs, r.2.2) h0 fun e => .inl (door e)

/-- A block whose last slice is a pubkey comparison hands no certificate on. -/
theorem flowBlock_pubkey {inp : X64Stream.Input} {xmm : X64Xmm.Plan} {edges : Array WindowEdges.Entry} {i : Nat} {l : List MachSlice} {sl : MachSlice}
    (hl : (inp.block i).slices.toList = l ++ [sl]) {g g' : WindowGuardPlan}
    (hk : (if sl.startPc == (inp.block i).startPc then (if edges[i]!.reuseNext then edges[i]!.kind else WindowEdges.firstKind (inp.block i)) else sl.kind) = .guarded2 g g')
    {ws ws' r2 r3 : UInt8} {a0 a1 : UInt32} (hop : ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1)
    (he : sl.endPc.toNat = sl.startPc.toNat + 16) (r : List Cert × Nat × Array (List Cert)) : (flowBlock ir inp xmm edges r i).1 = [] := by
  unfold flowBlock
  dsimp only
  rw [ite_eq_right (by
    rw [Array.isEmpty_iff, ← Array.toList_eq_nil_iff, hl]; simp), ← Array.foldl_toList, hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (if edges[i]!.reuseNext then edges[i]!.kind else WindowEdges.firstKind (inp.block i)) = kind at hk ⊢
  by_cases e : (sl.startPc == (inp.block i).startPc) = true
  · rw [ite_eq_left e] at hk ⊢
    exact flowSlice_pubkey (sl := { sl with kind }) hk hop he _
  · rw [ite_eq_right e] at hk ⊢
    exact flowSlice_pubkey hk hop he _

/-- **No certificate stands behind a pubkey comparison that ends block `i`.** -/
theorem behind_pubkey (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) {l : List MachSlice} {sl : MachSlice}
    (hl : ((drvInp (buildMachPlan ir cfg)).block i).slices.toList = l ++ [sl]) {g g' : WindowGuardPlan} (hk : slKind ir (buildMachPlan ir cfg) i sl = .guarded2 g g')
    {ws ws' r2 r3 : UInt8} {a0 a1 : UInt32} (hop : ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1)
    (he : sl.endPc.toNat = sl.startPc.toNat + 16) (hE : sl.endPc.toNat = ((drvInp (buildMachPlan ir cfg)).block i).endPc.toNat) :
    certsAt ir (buildMachPlan ir cfg) sl.endPc.toNat = [] := by
  have hn : (drvInp (buildMachPlan ir cfg)).headers.size = (buildMachPlan ir cfg).blocks.size := ofPlan_headers_size _
  have hs := planned_starts ir cfg wf.toPackedIrWf wf.numSlots_lt
  have hW := fun k (hk : k < (buildMachPlan ir cfg).blocks.size) => planned_walk (ir := ir) (cfg := cfg) wf F hk
  have Wi := hW i hi
  generalize buildMachPlan ir cfg = plan at *
  unfold certsAt certTable
  dsimp only
  split
  · rfl
  generalize hx : sl.endPc.toNat = x at *
  have key : ∀ n, n ≤ plan.blocks.size → ∀ r, r = (List.range n).foldl (flowBlock ir (drvInp plan) (drvXmm ir (drvInp plan)) (drvEdges ir (drvInp plan)))
      ([], ir.numSlots, Array.replicate ir.numSlots []) → r.2.2.getD x [] = [] ∧ (r.2.1 = x → r.1 = []) := by
    intro n
    induction n with
    | zero =>
      rintro _ r rfl
      refine ⟨?_, fun _ => rfl⟩
      show (Array.replicate ir.numSlots ([] : List Cert)).getD x [] = []
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    | succ n ih =>
      rintro hn' r rfl
      obtain ⟨h0, h1⟩ := ih (by omega) _ rfl
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl _ _ = r at h0 h1 ⊢
      have W := hW n (by omega)
      have hstop : x = ir.numSlots ∨ hotLeader ir x := by rw [hE]; exact Wi.bounds.stop
      obtain ⟨t1, t2⟩ := flowBlock_at (xmm := drvXmm ir (drvInp plan)) (edges := drvEdges ir (drvInp plan)) (x := x) W (fun h => by
        rcases hstop with e | e
        · have := W.bounds.le; omega
        · exact W.bounds.inner x h.1 h.2 e) r h0 h1
      refine ⟨t1, fun e => ?_⟩
      rw [t2] at e
      -- the block that ends at `x` is block `i`
      obtain rfl : n = i := by
        refine hs.inj n i (by show n < (drvInp plan).headers.size; omega) (by show i < (drvInp plan).headers.size; omega) (UInt32.toNat_inj.mp ?_)
        have b1 := W.bounds; have b2 := Wi.bounds
        have := b1.lt; have := b2.lt
        rcases Nat.lt_trichotomy ((drvInp plan).block n).startPc.toNat ((drvInp plan).block i).startPc.toNat with h | h | h
        · exact absurd b2.start (b1.inner _ h (by omega))
        · exact h
        · exact absurd b1.start (b2.inner _ h (by omega))
      exact flowBlock_pubkey hl hk hop (by rw [hx]; exact he) r
  rw [hn]
  exact (key _ (Nat.le_refl _) _ rfl).1

/-! ## The slice -/

theorem strides_first {p : PackedIrProg} {a b : Nat} (h : Strides p a b) (hlt : a < b) : a + (p.getSlot a).slotStride ≤ b := by
  cases h with
  | refl => omega
  | step h => exact h.le

/-- The vector plan does nothing at slot `pc`. -/
def NoHint (h : X64Xmm.Hint) : Prop := h.first.xmm = 0 ∧ h.second.xmm = 0 ∧ h.save0 = 0 ∧ h.save1 = 0 ∧ h.repair = []

theorem operands_pubkey {p : PackedIrProg} (wf : OperandWf p) {pc : Nat} (lt : pc < p.numSlots) {sp ct ca wa wb r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : p.getSlot pc = .macroOp .pubkeyEqBranch sp ct ca wa wb r2 r3 a0 a1) : wa.toNat < 2 ∧ wb.toNat < 2 := by
  have h := wf pc lt
  rw [hop] at h
  simp only [IrOpView.operandOk, macroOperandOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem base_ok {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {q : Nat} {ws : UInt8} {t b : Reg} {o : Int16} {d : UInt16}
    (h : p.getSlot q = .fastWinLoad ws .b8 t b o d) : rregOk b = true := by
  have := wf q (X64ColdMacro.slot_ne_lt hw (by rw [h]; simp))
  rw [h] at this
  simp only [IrOpView.operandOk, Bool.and_eq_true] at this
  exact this.2

/-- **The planner's slice of a pubkey comparison passes the check**: `sl` is a slice of planned block `i`, at a `pubkeyEqBranch`. The vector plan has no hint there, and block `i` neither takes a
    window check from the block in front of it nor hands one on. -/
theorem planned_pubkey (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) {fast : Bool} {i : Nat}
    (hi : i < (buildMachPlan ir cfg).blocks.size) {sl : MachSlice} (hsl : sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList)
    {sp ct ca wa wb r2 r3 : UInt8} {a0 a1 : UInt32} (hop : ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch sp ct ca wa wb r2 r3 a0 a1)
    (hint : NoHint (hintAt ir (buildMachPlan ir cfg) sl.startPc.toNat)) (hands : (drvEdges ir (drvInp (buildMachPlan ir cfg)))[i]!.reuseNext = false)
    (takes : takesB ir (buildMachPlan ir cfg) i = false) :
    sliceB ir (buildMachPlan ir cfg) (certTable ir (buildMachPlan ir cfg)) fast i (X64Stream.localSlice sl) = true := by
  have hn := X64ColdMacro.windowlessB_of_fits wf
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have hstr := B.strides F wf.operands
  have PS := planned_slices (ir := ir) (cfg := cfg) hi
  have eb := ofPlan_block (buildMachPlan ir cfg) i hi
  have hlt0 := X64ColdMacro.slot_ne_lt wf.toPackedIrWf (k := sl.startPc.toNat) (by rw [hop]; simp)
  have T := wf.tails _ hlt0
  rw [hop] at T
  have T' := T
  obtain ⟨⟨rfl, rfl, rfl, hne⟩, a, b, tA, tB, x, y, tA', oa, ob, da, db, e1, -, e3, -⟩ := T
  -- the planner's guards
  obtain ⟨id, hkind⟩ := (MachPlanWindowProofs.buildMachPlan_covered ir cfg _ hm sl hsl).2.resolve_left (fun h => by
    have := h 0
    rw [MachPlanWindowProofs.pubkey_guards (ir := Reach.directView ir) (id := 0) hop e3 e1] at this
    cases this)
  rw [MachPlanWindowProofs.pubkey_guards (ir := Reach.directView ir) (id := id) hop e3 e1] at hkind
  have hkind := (Option.some.inj hkind).symm
  -- where the slice lies
  obtain ⟨r1, r2', r3', r4, r5⟩ := chain_ranges S.chain hstr sl hsl
  have e16 : (ir.getSlot sl.startPc.toNat).slotStride = 16 := by rw [hop]; rfl
  have hblk := B.ends F wf.operands r4 (by omega) (by rw [hop]; rfl)
  rw [e16] at hblk
  have hend : sl.endPc.toNat = sl.startPc.toNat + 16 := by
    have := strides_first r5 (by omega)
    omega
  -- it is the last one
  have ho := chain_order S.chain hstr
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hsl
  obtain rfl : l2 = [] := by
    cases l2 with
    | nil => rfl
    | cons z l2 =>
      rw [hl] at ho
      have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 z List.mem_cons_self
      have h2 := chain_ranges S.chain hstr z (by rw [hl]; simp)
      omega
  have PS := PS.resolve_left fun h => by have := h.2 sl hsl; rw [hkind] at this; cases this
  rw [hl, List.map_append, List.map_cons, List.map_nil] at PS
  have none_ := fun g g' => behind_pubkey (ir := ir) (cfg := cfg) (g := g) (g' := g') wf F hi PS (ws := wa) (ws' := wb) (r2 := r2) (r3 := r3) (a0 := a0) (a1 := a1)
  obtain ⟨w0, w1⟩ := operands_pubkey wf.operands hlt0 hop
  have ba := base_ok wf.toPackedIrWf wf.operands e3
  have bb := base_ok wf.toPackedIrWf wf.operands e1
  have hfirst : ∀ z ∈ l1, z.endPc.toNat ≤ sl.startPc.toNat ∧ (buildMachPlan ir cfg).blocks[i]!.startPc.toNat < z.endPc.toNat := fun z hz => by
    rw [hl] at ho
    have h2 := chain_ranges S.chain hstr z (by rw [hl]; exact List.mem_append_left _ hz)
    exact ⟨(List.pairwise_append.mp ho).2.2 z hz sl List.mem_cons_self, by omega⟩
  have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc = (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [eb]; rfl
  have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc = (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [eb]; rfl
  clear hm B S hstr ho hl hsl eb
  generalize buildMachPlan ir cfg = plan at *
  have hk : slKind ir plan i (X64Stream.localSlice sl) = .guarded2 (spanGuard 0 wa false a oa 8 a0.toUInt16 32) (spanGuard 0 wb false b ob 0 (a0 >>> 16).toUInt16 32) := by
    have e0 : (X64Stream.localSlice sl).kind = .guarded2 (spanGuard 0 wa false a oa 8 a0.toUInt16 32) (spanGuard 0 wb false b ob 0 (a0 >>> 16).toUInt16 32) := by
      unfold X64Stream.localSlice; rw [hkind]; rfl
    unfold slKind
    split
    · rename_i h
      have h : sl.startPc = plan.blocks[i]!.startPc := (beq_iff_eq.mp h).trans eS
      have h0 : l1 = [] := by
        cases l1 with
        | nil => rfl
        | cons z l1 => have := hfirst z List.mem_cons_self; rw [h] at this; omega
      rw [h0] at PS
      have e2 : ((drvInp plan).block i).slices = #[X64Stream.localSlice sl] := Array.toList_inj.mp PS
      unfold kindAt WindowEdges.firstKind
      rw [hands, e2]
      exact e0
    · exact e0
  have C := none_ _ _ hk hop hend (by rw [eE]; show sl.endPc.toNat = _; omega)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hint
  have G0 := spanGuard_covers 0 wa false a oa 8 a0.toUInt16 32 (by decide) (by decide)
  have G1 := spanGuard_covers 0 wb false b ob 0 (a0 >>> 16).toUInt16 32 (by decide) (by decide)
  dsimp only at G0 G1
  have d0 := X64OpSimWinMacro.low16_toNat a0
  have d1 := X64OpSimWinMacro.high16_toNat a0
  have l0 := a0.toUInt16.toNat_lt
  have l1 := (a0 >>> 16).toUInt16.toNat_lt
  unfold sliceB
  dsimp only
  rw [hk]
  refine Bool.or_eq_true _ _ |>.mpr (.inr ?_)
  generalize spanGuard 0 wa false a oa 8 a0.toUInt16 32 = g0 at G0 ⊢
  generalize spanGuard 0 wb false b ob 0 (a0 >>> 16).toUInt16 32 = g1 at G1 ⊢
  obtain ⟨rfl, rfl, -, m0, s0⟩ := G0
  obtain ⟨rfl, rfl, -, m1, s1⟩ := G1
  have hs0 : ∀ {w : UInt8}, w.toNat < 2 → w = 0 ∨ w = 1 := fun {w} h => by
    rcases (by omega : w.toNat = 0 ∨ w.toNat = 1) with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  have hr : routedAt ir (drvInp plan) i = false := by unfold routedAt; rw [hands]; rfl
  unfold pubkeyB
  dsimp only
  rw [show (X64Stream.localSlice sl).startPc = sl.startPc from rfl, show (X64Stream.localSlice sl).endPc = sl.endPc from rfl, hop, e3, e1]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, takes, hr, Bool.or_self, Bool.and_false, Bool.not_false, hn, List.isEmpty_iff]
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, by omega⟩, ⟨trivial, by omega⟩, by omega, by omega⟩, ?_, trivial, hend, by rw [eE]; omega, trivial, C, by rw [k5]; rfl⟩
  unfold checksB saveB
  simp only [show (X64Stream.localSlice sl).startPc = sl.startPc from rfl, k1, k2, k3, k4, Bool.and_eq_true, beq_self_eq_true, Bool.true_or, Option.all_some, bne_iff_ne, ne_eq, List.all_cons, Option.toList_some,
    List.all_nil, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ba, bb, and_true, true_and]
  exact ⟨hne, ⟨⟨hs0 w0, by omega⟩, by omega⟩, ⟨hs0 w1, by omega⟩, by omega⟩

#trjitt_verify_axioms behind_pubkey
#trjitt_verify_axioms planned_pubkey

end Planned

end Trjitt.Backend.X64PubkeyCover
