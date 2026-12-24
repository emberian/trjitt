import Trjitt.Backend.Arm64RelocSmall
import Trjitt.Ir.TargetIrWf

/-!
# The target table of a planned program is small

The driver allocates at most 13 ids for each slot of the program, and a constant number behind the islands. So for a program of less than
`2 ^ 23` slots the size of the code decides `Fits`, and with it `relocOk` (`relocOk_of_planned`).
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.Arm64Relocation
open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdJccDispatch Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases
  from Trjitt.Backend.Arm64ColdStepper

set_option maxRecDepth 8192

/-! ## Slots -/

theorem slotFaults_le (f : UInt32 → Bool) (c : Bool) (op : IrOpView) : (slotFaults f c op).length ≤ 2 := by
  unfold slotFaults
  dsimp only
  (repeat' split) <;> simp

theorem allocFaults_ids (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) (t : TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub) :
    (allocFaults l pc cu t o q).2.1.size = o.size + l.length := (allocFaults_spec l pc cu t o q).1

theorem coldFaults_ids (ir : PackedIrProg) (e : EmitEnv) (stop ch : Nat) : ∀ (fuel pc used : Nat) (ts : Array TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub),
    (allocColdFaults.go ir e stop ch pc used fuel ts o q).2.1.size ≤ o.size + 2 * fuel := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ => Nat.le_refl _
  | succ n ih =>
    intro pc used ts o q
    unfold allocColdFaults.go
    split
    · exact Nat.le_add_right _ _
    · refine Nat.le_trans (ih _ _ _ _ _) ?_
      rw [allocFaults_ids]
      have := slotFaults_le e.isInvalidCallImm true (ir.getSlot pc)
      omega

/-- What the cold replays of the queued slices may allocate. -/
def owedD (l : List QueuedDeoptSlice) : Nat := (l.map fun x => 2 * (x.slice.endPc.toNat - x.slice.startPc.toNat)).sum
def owedO (l : List (UInt32 × ColdOocBlockDesc)) : Nat := (l.map fun x => 2 * (x.2.endPc.toNat - x.2.startPc.toNat)).sum

theorem owedD_push (d : Array QueuedDeoptSlice) (x : QueuedDeoptSlice) : owedD (d.push x).toList = owedD d.toList + 2 * (x.slice.endPc.toNat - x.slice.startPc.toNat) := by
  simp [owedD]

theorem owedO_push (d : Array (UInt32 × ColdOocBlockDesc)) (x : UInt32 × ColdOocBlockDesc) : owedO (d.push x).toList = owedO d.toList + 2 * (x.2.endPc.toNat - x.2.startPc.toNat) := by
  simp [owedO]

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

theorem slots_ids (isl : UInt32) (bi stop : Nat) : ∀ (n k : Nat) (t : SlotSt), (loop (slotNext ir plan isl bi stop) k n t).offs.size ≤ t.offs.size + 2 * n := by
  intro n
  induction n with
  | zero => exact fun _ _ => Nat.le_refl _
  | succ n ih =>
    intro k t
    refine Nat.le_trans (ih (k + 1) _) ?_
    have : (slotNext ir plan isl bi stop k t).offs.size ≤ t.offs.size + 2 := by
      have h : (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1.size ≤ t.offs.size + 2 := by
        unfold slotTraps
        rw [allocFaults_ids]
        have := slotFaults_le (baseEnv ir plan).isInvalidCallImm false (ir.getSlot t.pc)
        omega
      unfold slotNext
      split
      · split <;> exact h
      · exact Nat.le_add_right _ _
    omega

theorem guards_ids (d : UInt32) (l : List WindowGuardPlan) : ∀ t : SlotSt, (l.foldl (guardNext d) t).offs.size = t.offs.size + 2 * l.length ∧ (l.foldl (guardNext d) t).deopts = t.deopts := by
  induction l with
  | nil => exact fun t => ⟨rfl, rfl⟩
  | cons g l ih =>
    intro t
    obtain ⟨h1, h2⟩ := ih (guardNext d t g)
    have z : (guardNext d t g).offs.size = t.offs.size + 2 := by unfold guardNext guardAt; dsimp only; rw [set_size, Array.size_push, Array.size_push]
    rw [z] at h1
    exact ⟨h1.trans (by rw [List.length_cons]; omega), h2⟩

theorem head_ids (bi k : Nat) (t : SlotSt) : (sliceHead ir plan bi k t).offs.size + owedD (sliceHead ir plan bi k t).deopts.toList ≤
    t.offs.size + owedD t.deopts.toList + 6 + 2 * ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat) := by
  cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
  · rw [sliceHead_checks rfl h, (guards_ids _ _ _).1, (guards_ids _ _ _).2]
    have hl : (guardsOf (sliceAt ir plan bi k).kind).length ≤ 2 := by cases (sliceAt ir plan bi k).kind <;> simp [guardsOf]
    unfold checksFrom
    dsimp only
    rw [Array.size_push, Array.size_push, owedD_push]
    dsimp only
    omega
  · unfold sliceHead
    dsimp only
    rw [ite_eq_left h]
    dsimp only
    rw [Array.size_push]; omega

theorem sliceAt_bounds (bi k : Nat) : (sliceAt ir plan bi k).startPc = plan.blocks[bi]!.slices[k]!.startPc ∧ (sliceAt ir plan bi k).endPc = plan.blocks[bi]!.slices[k]!.endPc := by
  unfold sliceAt
  split <;> exact ⟨rfl, rfl⟩

theorem slice_ids (isl : UInt32) (bi k : Nat) (t : SlotSt) : (sliceNext ir plan isl bi k t).offs.size + owedD (sliceNext ir plan isl bi k t).deopts.toList ≤
    t.offs.size + owedD t.deopts.toList + 6 + 4 * (plan.blocks[bi]!.slices[k]!.endPc.toNat - plan.blocks[bi]!.slices[k]!.startPc.toNat) := by
  have h1 := slots_ids ir plan isl bi (sliceAt ir plan bi k).endPc.toNat ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 (sliceHead ir plan bi k t)
  have h2 := head_ids ir plan bi k t
  have h3 := (slots_rest (ir := ir) (plan := plan) isl bi (sliceAt ir plan bi k).endPc.toNat ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 (sliceHead ir plan bi k t)).2.1
  have z : (sliceNext ir plan isl bi k t).offs.size = (sliceSlots ir plan isl bi k t).offs.size := (bindBody_size _ _ _ _ _).trans (set_size _ _ _)
  have z2 : (sliceNext ir plan isl bi k t).deopts = (sliceHead ir plan bi k t).deopts := (edge_rest ir plan isl bi k _).2.2.2.2.1.trans h3
  have h1 : (sliceSlots ir plan isl bi k t).offs.size ≤ _ := h1
  rw [z, z2]
  rw [(sliceAt_bounds ir plan bi k).1, (sliceAt_bounds ir plan bi k).2] at h1 h2
  omega

/-! ## Blocks -/

/-- The slots of block `i`. -/
def len (i : Nat) : Nat := plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat

variable {ir plan} {cfg : CfgSummary} (hp : plan = buildMachPlan ir cfg)
include hp

theorem block_mem {i : Nat} (hi : i < plan.blocks.size) : plan.blocks[i]! ∈ (buildMachPlan ir cfg).blocks.toList := by
  rw [← hp, getElem!_pos plan.blocks i hi]; exact Array.getElem_mem_toList hi

theorem len_pos {i : Nat} (hi : i < plan.blocks.size) : 0 < len plan i := by
  have := buildMachPlan_block_lt ir cfg _ (block_mem hp hi)
  unfold len; omega

theorem slices_ids (isl : UInt32) {bi : Nat} (hb : bi < plan.blocks.size) : ∀ (n k : Nat) (t : SlotSt), k + (n + 1) = plan.blocks[bi]!.slices.size →
    (loop (sliceNext ir plan isl bi) k (n + 1) t).offs.size + owedD (loop (sliceNext ir plan isl bi) k (n + 1) t).deopts.toList ≤
      t.offs.size + owedD t.deopts.toList + 10 * (plan.blocks[bi]!.endPc.toNat - plan.blocks[bi]!.slices[k]!.startPc.toNat) := by
  have S := buildMachPlan_blockSlices ir cfg _ (block_mem hp hb)
  have pos : ∀ k, k < plan.blocks[bi]!.slices.size → plan.blocks[bi]!.slices[k]!.startPc.toNat < plan.blocks[bi]!.slices[k]!.endPc.toNat := fun k hk => by
    obtain ⟨j, N, m, f⟩ := S.slice k hk
    rw [f.endPc_eq]
    unfold sliceEnd
    have := f.nonempty; have := f.start_lt
    split
    · rw [toNat_toUInt32_of_lt ‹_›]; exact f.nonempty
    · exact f.start_lt
  intro n
  induction n with
  | zero =>
    intro k t hk
    have h := slice_ids ir plan isl bi k t
    have e := S.last_end
    rw [show plan.blocks[bi]!.slices.size - 1 = k by omega] at e
    have := pos k (by omega)
    rw [e] at h this
    show (sliceNext ir plan isl bi k t).offs.size + owedD (sliceNext ir plan isl bi k t).deopts.toList ≤ _
    omega
  | succ n ih =>
    intro k t hk
    have h := slice_ids ir plan isl bi k t
    have h2 := ih (k + 1) (sliceNext ir plan isl bi k t) (by omega)
    have := pos k (by omega)
    have e := S.chained k (by omega)
    obtain ⟨_, _, _, f⟩ := S.slice (k + 1) (by omega)
    have := f.start_lt
    have e := congrArg UInt32.toNat e
    show (loop (sliceNext ir plan isl bi) (k + 1) (n + 1) (sliceNext ir plan isl bi k t)).offs.size + owedD (loop (sliceNext ir plan isl bi) (k + 1) (n + 1) (sliceNext ir plan isl bi k t)).deopts.toList ≤ _
    omega

/-- The ids of an island so far, and those its footer may still take. -/
def all (t : HotSt) : Nat := t.offs.size + owedD t.deopts.toList + owedO t.ooc.toList

theorem block_ids (hB : plan.blocks.size < 2 ^ 32) (isl : UInt32) (stop : Nat) {bi : Nat} (hb : bi < plan.blocks.size) (t : HotSt) :
    all (blockNext ir plan isl stop bi t) ≤ all t + 13 * len plan bi := by
  have S := buildMachPlan_blockSlices ir cfg _ (block_mem hp hb)
  have hl := len_pos hp hb
  have hs := S.size_pos
  have h := slices_ids hp isl hb (plan.blocks[bi]!.slices.size - 1) 0 (blockHead plan bi t) (by omega)
  rw [show plan.blocks[bi]!.slices.size - 1 + 1 = plan.blocks[bi]!.slices.size - 0 by omega, S.first] at h
  have h : (blockNext ir plan isl stop bi t).offs.size + owedD (blockNext ir plan isl stop bi t).deopts.toList ≤ _ := h
  have z : (blockHead plan bi t).offs.size = t.offs.size + 1 := by
    show ((t.offs.set! bi _).push 0).size = _
    rw [Array.size_push, set_size]
  rw [z] at h
  have o : owedO (blockNext ir plan isl stop bi t).ooc.toList ≤ owedO t.ooc.toList + 2 * len plan bi := by
    unfold blockNext
    dsimp only
    split
    · rw [owedO_push]
      dsimp only
      rw [(descOf_spec hp hB hb).1, (descOf_spec hp hB hb).2.1]
      exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  have h : _ ≤ t.offs.size + 1 + owedD t.deopts.toList + 10 * len plan bi := h
  unfold all
  omega

/-- The slots of `n` blocks from `lo` on. -/
def lens (plan : MachPlan) (lo n : Nat) : Nat := ((List.range' lo n).map (len plan)).sum

omit hp in
theorem lens_add (lo n m : Nat) : lens plan lo (n + m) = lens plan lo n + lens plan (lo + n) m := by
  unfold lens
  rw [← List.range'_append_1, List.map_append, List.sum_append]

theorem hot_ids (hB : plan.blocks.size < 2 ^ 32) (isl : UInt32) (stop : Nat) : ∀ (n lo : Nat) (t : HotSt), lo + n ≤ plan.blocks.size →
    all (loop (blockNext ir plan isl stop) lo n t) ≤ all t + 13 * lens plan lo n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => Nat.le_add_right _ _
  | succ n ih =>
    intro lo t h
    have h1 := block_ids hp hB isl stop (show lo < plan.blocks.size by omega) t
    have h2 := ih (lo + 1) (blockNext ir plan isl stop lo t) (by omega)
    have e : lens plan lo (n + 1) = len plan lo + lens plan (lo + 1) n := by unfold lens; rw [List.range'_succ, List.map_cons, List.sum_cons]
    show all (loop (blockNext ir plan isl stop) (lo + 1) n (blockNext ir plan isl stop lo t)) ≤ _
    omega

/-! ## Footers -/

omit hp in
theorem faults_ids (isl : UInt32) (l : List QueuedFaultStub) : ∀ t : ColdSt, (l.foldl (faultStep ir plan isl) t).offs.size = t.offs.size := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro t
    refine (ih _).trans ?_
    unfold faultStep faultNext
    dsimp only
    split <;> exact set_size _ _ _

omit hp in
theorem native_ids (isl : UInt32) (sp ep ch : Nat) (o : Array UInt32) (b : CodeBuf) (t : ByteArray) (c : UInt32) :
    (emitFaultStubs (coldEnv ir plan isl) (fid plan 17) (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).2.2 b (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).2.1 t c).2.1.size ≤ o.size + 2 * (ep - sp) := by
  have h := coldFaults_ids ir (coldEnv ir plan isl) ep ch (ep - sp) sp 0 #[] o #[]
  let s : ColdSt := { start ir plan with offs := (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).2.1, buf := b, table := t, count := c }
  have e := faultStep_fold ir plan isl (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).2.2.toList s
  have e2 := faults_ids (ir := ir) (plan := plan) isl (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).2.2.toList s
  rw [e] at e2
  rw [faultStubs_eq]
  exact Nat.le_trans (Nat.le_of_eq e2) h

omit hp in
theorem oocs_ids (isl : UInt32) (l : List (UInt32 × ColdOocBlockDesc)) : ∀ t : ColdSt, (l.foldl (oocNext ir plan isl) t).offs.size ≤ t.offs.size + owedO l := by
  induction l with
  | nil => exact fun _ => Nat.le_refl _
  | cons x l ih =>
    intro t
    have h : (oocNext ir plan isl t x).offs.size ≤ t.offs.size + 2 * (x.2.endPc.toNat - x.2.startPc.toNat) := by
      have z := set_size t.offs x.1.toNat t.buf.bytes.size.toUInt32
      unfold oocNext
      dsimp only
      split
      · dsimp only; omega
      split
      · dsimp only; omega
      split
      · dsimp only; omega
      · refine Nat.le_trans (native_ids isl _ _ _ _ _ _ _) ?_
        rw [z]; exact Nat.le_refl _
    have := ih (oocNext ir plan isl t x)
    have e : owedO (x :: l) = 2 * (x.2.endPc.toNat - x.2.startPc.toNat) + owedO l := by simp [owedO]
    show (l.foldl _ (oocNext ir plan isl t x)).offs.size ≤ _
    omega

omit hp in
theorem deopts_ids (isl : UInt32) (l : List QueuedDeoptSlice) : ∀ t : ColdSt, (l.foldl (deoptNext ir plan isl) t).offs.size ≤ t.offs.size + owedD l := by
  induction l with
  | nil => exact fun _ => Nat.le_refl _
  | cons x l ih =>
    intro t
    have h : (deoptNext ir plan isl t x).offs.size ≤ t.offs.size + 2 * (x.slice.endPc.toNat - x.slice.startPc.toNat) := by
      have z := set_size t.offs x.targetId.toNat t.buf.bytes.size.toUInt32
      unfold deoptNext
      dsimp only
      split
      · dsimp only; omega
      · refine Nat.le_trans (native_ids isl _ _ _ _ _ _ _) ?_
        rw [z]; exact Nat.le_refl _
    have := ih (deoptNext ir plan isl t x)
    have e : owedD (x :: l) = 2 * (x.slice.endPc.toNat - x.slice.startPc.toNat) + owedD l := by simp [owedD]
    show (l.foldl _ (deoptNext ir plan isl t x)).offs.size ≤ _
    omega

omit hp in
theorem misses_ids (l : List QueuedWinMiss) : ∀ t : ColdSt, (l.foldl (missNext plan) t).offs.size = t.offs.size := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => exact fun t => (ih _).trans (set_size _ _ _)

theorem island_ids (hB : plan.blocks.size < 2 ^ 32) (t : ColdSt) (y : Arm64Island) (h1 : y.startBlk ≤ y.endBlk) (h2 : y.endBlk ≤ plan.blocks.size) :
    (islandNext ir plan t y).offs.size ≤ t.offs.size + 13 * lens plan y.startBlk (y.endBlk - y.startBlk) := by
  have h : all (hot ir plan y t.buf t.offs) ≤ t.offs.size + 0 + 0 + _ := hot_ids hp hB y.islandId y.endBlk (y.endBlk - y.startBlk) y.startBlk ⟨t.buf, t.offs, #[], #[], #[], #[], false, false⟩ (by omega)
  unfold all at h
  rw [islandNext_eq]
  have a1 := deopts_ids (ir := ir) (plan := plan) y.islandId (hot ir plan y t.buf t.offs).deopts.toList (behindMisses ir plan t y)
  have a2 : (behindMisses ir plan t y).offs.size = _ := misses_ids (hot ir plan y t.buf t.offs).misses.toList (behindOoc ir plan t y)
  have a3 : (behindOoc ir plan t y).offs.size ≤ _ := oocs_ids (ir := ir) (plan := plan) y.islandId (hot ir plan y t.buf t.offs).ooc.toList (behindFaults ir plan t y)
  have a4 : (behindFaults ir plan t y).offs.size = (hot ir plan y t.buf t.offs).offs.size := faults_ids (ir := ir) (plan := plan) y.islandId (hot ir plan y t.buf t.offs).faults.toList (footer ir plan t y)
  omega

theorem islands_ids (hB : plan.blocks.size < 2 ^ 32) : ∀ {l : List Arm64Island} {a b : Nat}, Chain a l b → b ≤ plan.blocks.size → ∀ t : ColdSt,
    (l.foldl (islandNext ir plan) t).offs.size ≤ t.offs.size + 13 * lens plan a (b - a) := by
  intro l a b h
  induction h with
  | nil => exact fun _ _ => Nat.le_add_right _ _
  | @cons a b y l h1 h2 h3 ih =>
    intro hb t
    have hl := h3.le.1
    have r1 := island_ids hp hB t y (by omega) (by omega)
    have r2 := ih hb (islandNext ir plan t y)
    have e := lens_add (plan := plan) a (y.endBlk - a) (b - y.endBlk)
    rw [show y.endBlk - a + (b - y.endBlk) = b - a by omega, show a + (y.endBlk - a) = y.endBlk by omega] at e
    rw [h1] at r1
    show (l.foldl _ (islandNext ir plan t y)).offs.size ≤ _
    omega

/-- The slots of the blocks `0 .. n`, block after block. -/
def slotsOf (plan : MachPlan) : Nat → List Nat
  | 0 => []
  | n + 1 => slotsOf plan n ++ List.range' plan.blocks[n]!.startPc.toNat (len plan n)

omit hp in
theorem slotsOf_length : ∀ n, (slotsOf plan n).length = lens plan 0 n
  | 0 => rfl
  | n + 1 => by
    rw [slotsOf, List.length_append, slotsOf_length n, List.length_range', lens_add 0 n 1, Nat.zero_add]
    simp [lens]

omit hp in
theorem mem_slotsOf {x : Nat} : ∀ {n : Nat}, x ∈ slotsOf plan n → ∃ k, k < n ∧ plan.blocks[k]!.startPc.toNat ≤ x ∧ x < plan.blocks[k]!.endPc.toNat
  | 0, h => by cases h
  | n + 1, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, h⟩ := mem_slotsOf h; exact ⟨k, by omega, h⟩
    · have := List.mem_range'_1.mp h
      unfold len at this
      exact ⟨n, by omega, by omega, by omega⟩

/-- **The blocks do not overlap**, in whatever order they are laid out: together they have no more slots than the program. -/
theorem lens_le (hn : ir.numSlots < 2 ^ 32) (hir : PackedIrWf ir) : lens plan 0 plan.blocks.size ≤ ir.numSlots := by
  have cov : ∀ k, k < plan.blocks.size → plan.blocks[k]!.endPc.toNat ≤ ir.numSlots := fun k hk =>
    ((buildMachPlan_wf ir cfg hir hn).blocks_cov _ (block_mem hp hk)).2.1
  have dis : ∀ {i j : Nat}, i ≠ j → i < plan.blocks.size → j < plan.blocks.size →
      plan.blocks[i]!.endPc.toNat ≤ plan.blocks[j]!.startPc.toNat ∨ plan.blocks[j]!.endPc.toNat ≤ plan.blocks[i]!.startPc.toNat := by
    subst hp; exact fun h hi hj => buildMachPlan_blocks_disjoint ir cfg hn h hi hj
  have nodup : ∀ n, n ≤ plan.blocks.size → (slotsOf plan n).Nodup := by
    intro n
    induction n with
    | zero => exact fun _ => List.nodup_nil
    | succ n ih =>
      intro h
      refine List.nodup_append.mpr ⟨ih (by omega), List.nodup_range', fun a ha b hb e => ?_⟩
      obtain ⟨k, hk, h1, h2⟩ := mem_slotsOf ha
      have h3 := List.mem_range'_1.mp hb
      unfold len at h3
      rcases dis (show k ≠ n by omega) (by omega) (by omega) with d | d <;> omega
  rw [← slotsOf_length]
  exact BlockOrder.length_le_of_lt _ _ (nodup _ (Nat.le_refl _)) fun x hx => by
    obtain ⟨k, hk, -, h⟩ := mem_slotsOf hx
    exact Nat.lt_of_lt_of_le h (cov k hk)

/-! ## The tail -/

omit hp

theorem case_ids (p : Cur) (tag : UInt8) (f : CodeBuf → CodeBuf) (l : UInt32) : (emitArm64ColdCase p tag f l).2.size = p.2.size + 1 := by
  obtain ⟨b, o⟩ := p
  unfold emitArm64ColdCase
  dsimp only
  rw [set_size, Array.size_push]

theorem jcc_ids (p : Cur) (w : Bool) (a b : UInt32) : (emitArm64ColdJccDispatch p w a b).2.size ≤ p.2.size + 11 := by
  obtain ⟨c, o⟩ := p
  have fold : ∀ (f : Cur → UInt8 × BitVec 4 → Cur), (∀ q y, (f q y).2.size = q.2.size + 1) → ∀ (l : List (UInt8 × BitVec 4)) (q : Cur), (l.foldl f q).2.size = q.2.size + l.length := by
    intro f hf l
    induction l with
    | nil => exact fun _ => rfl
    | cons y l ih => intro q; rw [List.foldl_cons, ih, hf, List.length_cons]; omega
  unfold emitArm64ColdJccDispatch
  dsimp only
  rw [fold _ (fun q y => by obtain ⟨q1, q2⟩ := q; obtain ⟨y1, y2⟩ := y; dsimp only; rw [set_size, Array.size_push])]
  dsimp only [List.length]
  rw [set_size, Array.size_push]; omega

theorem cases_ids (p : Cur) (a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 c5 c6 : UInt32) :
    (emitArm64ColdMemAndEndianCases (emitArm64ColdAlu32Cases (emitArm64ColdAlu64Cases p a1 a2 a3) b1 b2 b3) c1 c2 c3 c4 c5 c6).2.size ≤ p.2.size + 100 := by
  unfold emitArm64ColdMemAndEndianCases emitArm64ColdAlu32Cases emitArm64ColdAlu64Cases
  dsimp only
  simp only [case_ids]
  omega

theorem mid_ids (p : Cur) (mc : Arm64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32) : (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9).2.size ≤ p.2.size + 40 := by
  unfold emitArm64ColdMidCases
  dsimp only
  have key : ∀ (c : Bool) (s : Cur) (t : UInt8) (f : CodeBuf → CodeBuf) (l : UInt32), (if c = true then emitArm64ColdCase s t f l else s).2.size ≤ s.2.size + 1 := fun c s t f l => by
    cases c
    · exact Nat.le_add_right _ _
    · exact Nat.le_of_eq (case_ids _ _ _ _)
  rw [set_size, Array.size_push, case_ids]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (key _ _ _ _ _) 1) 1) ?_
  rw [case_ids]
  dsimp only
  rw [set_size]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (jcc_ids _ _ _ _) 1) 1) 1) 1) ?_
  dsimp only
  rw [Array.size_push, set_size]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (jcc_ids _ _ _ _) 1) 11) 1) 1) 1) 1) ?_
  dsimp only
  rw [Array.size_push, case_ids, case_ids]
  omega

theorem core_ids (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (mc : Option Arm64ColdMidConfig) (d : Nat) (fx : Bool) :
    (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 mc d fx).2.size ≤ o.size + 200 := by
  unfold emitArm64ColdStepperCore
  dsimp only
  cases mc with
  | none =>
    dsimp only
    simp only [set_size]
    refine Nat.le_trans (cases_ids _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    simp only [Array.size_push, set_size]; omega
  | some mc =>
    dsimp only
    simp only [Array.size_push, set_size]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (mid_ids _ mc _ _ _ _ _ _ _ _ _) (Nat.add_le_add_right (cases_ids _ _ _ _ _ _ _ _ _ _ _ _ _) 40)) 4) ?_
    simp only [Array.size_push, set_size]; omega

theorem finish_ids (t : ColdSt) : (finish ir plan t).2.size ≤ t.offs.size + 200 := by
  have pt : ∀ (id : UInt32) (f : CodeBuf → CodeBuf) (p : Cur), (put id f p).2.size = p.2.size := fun _ _ _ => set_size _ _ _
  have it : ∀ (c : Prop) [Decidable c] (q p : Cur), q.2.size = p.2.size → (if c then q else p).2.size = p.2.size := fun c _ q p h => by
    split
    · exact h
    · rfl
  have h1 : ∀ p : Cur, (helpers ir plan p).2.size = p.2.size := fun p => by
    unfold helpers returnHelper syscallHelper storeHelper loadHelper epilogues
    dsimp only
    rw [it _ _ _ (pt _ _ _), it _ _ _ (pt _ _ _)]
    simp only [pt]
  have h2 : ∀ (b : Bool) (p : Cur), (winLoadHelper plan b p).2.size = p.2.size := fun b p => it _ _ _ (pt _ _ _)
  have h3 : ∀ (b : Bool) (p : Cur), (winStoreHelper plan b p).2.size = p.2.size := fun b p => it _ _ _ (pt _ _ _)
  have h4 : ∀ n b (p : Cur), (faultTable plan n b p).2.size = p.2.size := fun n b p => it _ _ _ ((pt _ _ _).trans (pt _ _ _))
  have h5 : ∀ n b (p : Cur), (pureTable plan n b p).2.size = p.2.size := fun n b p => it _ _ _ ((pt _ _ _).trans (pt _ _ _))
  have h6 : ∀ n b (p : Cur), (stepTable plan n b p).2.size = p.2.size := fun n b p => it _ _ _ ((pt _ _ _).trans (pt _ _ _))
  have h7 : ∀ n b (p : Cur), (deoptTable plan n b p).2.size = p.2.size := fun n b p => it _ _ _ ((pt _ _ _).trans (pt _ _ _))
  have h8 : ∀ n q (p : Cur), (stepper ir plan n q p).2.size ≤ p.2.size + 200 := fun n q p => by
    unfold stepper
    split
    · dsimp only
      have := core_ids p.1 (p.2.set! (fid plan 25).toNat p.1.bytes.size.toUInt32) (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) q.words.size (fixedFrame4K ir.version plan.cfg)
      rw [set_size] at this
      split <;> (rw [pt]; exact this)
    · exact Nat.le_add_right _ _
  have h9 : ∀ e m (p : Cur), (callxTail ir plan e m p).2.size = p.2.size := fun e m p => by
    unfold callxTail
    split
    · dsimp only
      rw [set_size, pt, pt, pt]
    · rfl
  unfold finish
  rw [h9]
  refine Nat.le_trans (h8 _ _ _) ?_
  rw [h7, h6, h5, h4, h3, h2, h1]
  exact Nat.le_refl _

/-- **The size of the code decides `Fits`.** -/
theorem fits_of_code {cfg : CfgSummary} (hwf : TargetIrWf ir) (hp : plan = buildMachPlan ir cfg) (h : (fin ir plan).1.bytes.size < 2 ^ 32) : Fits ir plan := by
  refine ⟨h, ?_⟩
  have hn := hwf.slots_lt
  have hn' : ir.numSlots < 2 ^ 32 := hwf.numSlots_lt
  have hb : plan.blocks.size ≤ ir.numSlots ∧ lens plan 0 plan.blocks.size ≤ ir.numSlots := by
    have b := X64DriverTotal.planned_index_le ir cfg hwf.toPackedIrWf hn'
    rw [← hp] at b
    exact ⟨b, lens_le hp hn' hwf.toPackedIrWf⟩
  have c := islands_ids hp (by omega) (parts_chain ir plan (baseEnv ir plan)) (Nat.le_refl _) (start ir plan)
  rw [Array.foldl_toList, show (start ir plan).offs.size = plan.blocks.size + 29 + plan.blocks.size from Array.size_replicate, Nat.sub_zero] at c
  have c : (cold ir plan).offs.size ≤ _ := c
  have d := finish_ids (ir := ir) (plan := plan) (cold ir plan)
  show (finish ir plan (cold ir plan)).2.size < 2 ^ 32
  omega

/-- **No branch of a planned program is truncated**, when its code is smaller than 1 MiB. -/
theorem relocOk_of_planned {cfg : CfgSummary} (hwf : TargetIrWf ir) (hp : plan = buildMachPlan ir cfg) (h : (fin ir plan).1.bytes.size < 2 ^ 20) :
    relocOk (fin ir plan).1 (fin ir plan).2 = true :=
  relocOk_of_code_small (fits_of_code hwf hp (Nat.lt_trans h (by decide))) h

end Phases

#trjitt_verify_axioms fits_of_code
#trjitt_verify_axioms relocOk_of_planned

end Trjitt.Backend.Arm64Driver
