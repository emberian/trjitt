import Trjitt.Backend.X64ColdDeoptAt
import Trjitt.Backend.X64WinFlags
import Trjitt.Backend.X64BlockChain

/-!
# Labels bound inside a block

A guarded slice binds two labels in the hot code that the cold phase jumps back to. `leaves_hot`: the blocks behind it rebind no
label but guest pcs. `hot_label`: a label no stub or deopt task is waiting for keeps the offset the hot code gave it.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64BlockRun

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-! ## Slices, loops, blocks -/

section
variable {L : List Nat} {s : EmitState}

instance leaves_push (t : EmitState) (d : ColdDeoptTask) [h : Leaves L s t] : Leaves L s (t.pushColdDeopt d) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.grow (.inl rfl) rfl

instance leaves_probeSite (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Leaves L s st] : Leaves L s (emitProbeSite st g spill deopt) := by
  unfold emitProbeSite; dsimp only; infer_instance

instance leaves_firstProbe (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Leaves L s st] : Leaves L s (firstProbe st g spill deopt).1 := by
  unfold firstProbe; dsimp only; infer_instance

instance leaves_coveredEdge (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) [h : Leaves L s st] : Leaves L s (emitCoveredEdge ir plan st pc route) := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance leaves_restore (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) [h : Leaves L s st] : Leaves L s (restoreWindow st g u spill miss) := by
  unfold restoreWindow; dsimp only; infer_instance

instance leaves_saveWindows (st : EmitState) (h : X64Xmm.Hint) [Leaves L s st] : Leaves L s (saveWindows st h) := by
  unfold saveWindows; dsimp only; infer_instance

end

theorem leaves_slice {L : List Nat} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (sl : MachSlice)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan)
    (hb : ∀ id, body = some id → ∀ t, Binds L st t id) : Leaves L st (emitX64Slice ir plan st blk sl body route xmm) := by
  unfold emitX64Slice
  cases body with
  | none =>
    dsimp only
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> infer_instance
  | some id =>
    haveI := hb id rfl
    dsimp only
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> infer_instance

theorem leaves_loopGuards {L : List Nat} (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) :
    Leaves L st (loopGuards st blk kind ooc) := by
  unfold loopGuards
  cases kind with
  | plain => exact .refl L st
  | guarded1 a => dsimp only; infer_instance
  | guarded2 a b => dsimp only; infer_instance

instance leaves_guards {L : List Nat} {s : EmitState} (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32)
    [h : Leaves L s st] : Leaves L s (loopGuards st blk kind ooc) := h.trans (leaves_loopGuards ..)

instance leaves_iteration {L : List Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (tail : LoopSuperblock.Tail) (redirect : Option (UInt32 × Bool)) [Leaves L s st] :
    Leaves L s (emitIteration ir plan st blk tail redirect) := by
  unfold emitIteration; dsimp only; infer_instance

theorem leaves_loop_block {L : List Nat} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (kind : SliceKind)
    (loop : LoopSuperblock.Plan) (ooc : UInt32) (child : Option (MachBlock × UInt32)) :
    Leaves L st (emitLoop ir plan st blk kind loop ooc child) := by
  unfold emitLoop
  simp only [LoopSuperblock.copies, List.foldl]
  rcases child with _ | ⟨c, cold⟩ <;> dsimp only <;> split <;> infer_instance

theorem Binds.later {L : List Nat} {s u : EmitState} {id : UInt32} (h : ∀ t, Binds L s t id) (w : Leaves L s u)
    (hs : s.targets.skip = 0) (hid : id.toNat ∈ L ∨ u.targetOffs.size ≤ id.toNat) : ∀ t, Binds L u t id := fun _ => ⟨fun _ _ => hid⟩

theorem leaves_ordinary {L : List Nat} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan)
    (hb : ∀ id, body = some id → id.toNat ∈ L) :
    Leaves L st (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm) := by
  have fold : ∀ t, Leaves L st t → Leaves L st (blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } body route xmm
      else emitX64Slice ir plan acc blk sl (xmm := xmm)) t) := by
    intro t ht
    rw [← Array.foldl_toList]
    refine ht.trans (leaves_foldl _ _ (fun u sl _ => ?_) _)
    split
    · exact leaves_slice _ _ _ _ _ _ _ _ fun id he _ => ⟨fun _ _ => .inl (hb id he)⟩
    · exact leaves_slice _ _ _ _ _ _ _ _ fun id he => nomatch he
  unfold emitOrdinaryBlock
  cases ooc? with
  | none =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)
  | some ooc =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)

theorem leaves_open {L : List Nat} (st : EmitState) (inc : UInt16) (pc : UInt32) (hp : pc.toNat ∈ L) : Leaves L st (blockOpen st inc pc) := by
  haveI : ∀ t, Binds L st t pc := fun _ => ⟨fun _ _ => .inl hp⟩
  unfold blockOpen blockHead
  dsimp only
  split <;> infer_instance

theorem leaves_block {L : List Nat} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32) (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock)
    (hp : blk.startPc.toNat ∈ L) (hb : ∀ id, body = some id → id.toNat ∈ L) :
    Leaves L st (emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock) := by
  rw [emitX64Block_split]
  refine (leaves_open st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc hp).trans ?_
  generalize blockOpen st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc = t
  have ord := leaves_ordinary (L := L) ir plan t blk ooc? kind body route xmm hb
  unfold blockRest
  dsimp only
  generalize hX : (if (body.isSome || route.isSome) = true then _ else _ : EmitState) = X
  haveI : Leaves L t X := by
    rw [← hX]
    split
    · exact ord
    · cases ooc? with
      | none => exact ord
      | some ooc =>
        dsimp only
        split
        · exact leaves_loop_block ..
        · exact ord
  infer_instance

/-- **The blocks from `i` on rebind only guest pcs** and the private label block `i` takes from the block in front of it. -/
theorem leaves_hot {ir : PackedIrProg} {inp : X64Stream.Input} (hs : StartsWf ir inp) {i : Nat} (hi : i ≤ inp.headers.size)
    (hS : (sHot ir inp).targetOffs.size < 2 ^ 32) (hk : (hot ir inp i).1.targets.skip = 0) :
    ∀ x, ir.numSlots ≤ x → x < (hot ir inp i).1.targetOffs.size → (∀ id, (hot ir inp i).2 = some id → id.toNat ≠ x) →
      (sHot ir inp).targetOffs[x]! = (hot ir inp i).1.targetOffs[x]! := by
  have size : ∀ d, i + d ≤ inp.headers.size → (hot ir inp (i + d)).1.targetOffs.size ≤ (sHot ir inp).targetOffs.size := fun d hd => by
    have := (hotW ir inp (i + d) (inp.headers.size - (i + d))).size
    rw [Nat.add_sub_cancel' hd] at this; exact this
  have key : ∀ d, i + d ≤ inp.headers.size → ∀ x, ir.numSlots ≤ x → x < (hot ir inp i).1.targetOffs.size →
      (∀ id, (hot ir inp i).2 = some id → id.toNat ≠ x) →
      (hot ir inp (i + d)).1.targetOffs[x]! = (hot ir inp i).1.targetOffs[x]! ∧
      (hot ir inp i).1.targetOffs.size ≤ (hot ir inp (i + d)).1.targetOffs.size ∧ (hot ir inp (i + d)).1.targets.skip = 0 ∧
      ∀ id, (hot ir inp (i + d)).2 = some id → id.toNat ≠ x := by
    intro d
    induction d with
    | zero => exact fun _ x _ _ h0 => ⟨rfl, Nat.le_refl _, hk, h0⟩
    | succ d ih =>
      intro hd x hx hlt h0
      obtain ⟨e1, e2, e3, e4⟩ := ih (by omega) x hx hlt h0
      have hsz := size (d + 1) hd
      have hj : i + d < inp.headers.size := by omega
      have wI : Leaves [] (hot ir inp (i + d)).1 (blockIn ir inp (i + d) (hot ir inp (i + d)).1) := by
        unfold blockIn; split
        · infer_instance
        · exact .refl _ _
      let L : List Nat := (inp.block (i + d)).startPc.toNat :: ((hot ir inp (i + d)).2.map UInt32.toNat).toList
      have w : Leaves L (blockIn ir inp (i + d) (hot ir inp (i + d)).1) (hot ir inp (i + d + 1)).1 :=
        leaves_block _ _ _ (i + d) _ _ _ _ _ _ _ _ _ List.mem_cons_self fun id he => by
          simp only [L, he, Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false, or_true]
      have W := (wI.mono (M := L) (fun _ h => absurd h List.not_mem_nil)).trans w
      have hn : x ∉ L := fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · have := hs.lt (i + d) hj; omega
        · cases hb : (hot ir inp (i + d)).2 with
          | none => rw [hb] at hm; simp at hm
          | some id => rw [hb] at hm; have := e4 id hb; simp at hm; omega
      refine ⟨(W.keep (by show (hot ir inp (i + (d + 1))).1.targetOffs.size < _; omega) e3 x (by omega) hn).trans e1,
        Nat.le_trans e2 W.size, by rw [show i + (d + 1) = i + d + 1 from rfl, W.targets]; exact e3, fun id he => ?_⟩
      change (routeAt ir inp (i + d) (hot ir inp (i + d)).1).map Prod.fst = some id at he
      unfold routeAt at he
      split at he
      · rename_i hr
        cases he
        have z : (hot ir inp (i + d)).1.allocTarget.1.targetOffs.size ≤ (hot ir inp (i + d + 1)).1.targetOffs.size := by
          have := w.size; unfold blockIn at this; rw [ite_eq_left hr] at this; exact this
        rw [alloc_size] at z
        have hsz' : (hot ir inp (i + d + 1)).1.targetOffs.size ≤ (sHot ir inp).targetOffs.size := hsz
        have en : (hot ir inp (i + d)).1.allocTarget.2.toNat = (hot ir inp (i + d)).1.targetOffs.size := by
          rw [(allocTarget_facts _).2.2.1, e3, alloc_id (by omega)]
        rw [en]
        omega
      · cases he
  intro x hx hlt h0
  have := (key (inp.headers.size - i) (by omega) x hx hlt h0).1
  rw [Nat.add_sub_cancel' hi] at this
  exact this

/-- An id something is waiting for was allocated. -/
theorem pending_lt {B : Nat} {s : EmitState} (G : Good B s) {i : Nat} (h : Pending s i) : i < s.targetOffs.size := by
  rcases h with (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨k, v, hk, rfl⟩) | ⟨d, hd, hi⟩
  · exact (G.ids.fault f hf).2
  · exact (G.ids.exit f hf).2
  · exact (G.ids.shared k v hk).2
  · obtain ⟨a1, a2, a3⟩ := G.ids.deopt d hd
    unfold taskIds at hi
    rw [List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · exact a1.2
    · cases hx : d.external with
      | none => rw [hx] at hi; simp at hi
      | some e => rw [hx] at hi; simp at hi; rw [hi]; exact (a3 e hx).2
    · split at hi
      · rw [List.mem_singleton] at hi; rw [hi]; exact a2.2
      · cases hi

theorem pending_alloc (s : EmitState) (i : Nat) : Pending s.allocTarget.1 i ↔ Pending s i := by
  obtain ⟨_, _, _, h4, h5, h6, h7, _⟩ := allocTarget_facts s
  unfold Pending StubId; rw [h4, h5, h6, h7]

/-! ## To the end of the image -/

section Final
variable {ir : PackedIrProg} {plan : MachPlan}

/-- A label nothing is waiting for keeps the offset the hot code gave it, up to the shared runtime code. -/
theorem free_keep (h : DriverFits ir plan) {i : Nat} (hB : fixedIds ir (drvInp plan) ≤ i)
    (hi : i < (sHot ir (drvInp plan)).targetOffs.size) (hp : ¬ Pending (sHot ir (drvInp plan)) i) :
    i < (sFault ir (drvInp plan)).targetOffs.size ∧ (sFault ir (drvInp plan)).targetOffs[i]! = (sHot ir (drvInp plan)).targetOffs[i]! := by
  have hSm : Small (sDeopt ir (drvInp plan)) := small_ooc h (Nat.zero_le _)
  have hskH : (sHot ir (drvInp plan)).targets.skip = 0 := (good_hot h (Nat.le_refl _)).skip
  have L1 : Leaves ((sHot ir (drvInp plan)).coldDeopts.toList.flatMap taskIds) (sHot ir (drvInp plan)) (sDeopt ir (drvInp plan)) := by
    unfold sDeopt deoptPhase
    rw [← Array.foldl_toList]
    exact leaves_foldl _ _ (fun t d hd => (leaves_deoptNext ir _ d t).mono fun x hx => List.mem_flatMap.mpr ⟨d, hd, hx⟩) _
  have hnl : i ∉ (sHot ir (drvInp plan)).coldDeopts.toList.flatMap taskIds := fun hx => by
    obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp hx
    exact hp (.inr ⟨d, Array.mem_toList_iff.mp hd, hx⟩)
  have e1 := L1.keep hSm.1 hskH i hi hnl
  have hskS : (sDeopt ir (drvInp plan)).targets.skip = 0 := by rw [L1.targets]; exact hskH
  have k2 : ∀ j, j ≤ plan.coldOocDescs.size → (sOoc ir (drvInp plan) j).targetOffs[i]! = (sHot ir (drvInp plan)).targetOffs[i]! ∧
      i < (sOoc ir (drvInp plan) j).targetOffs.size ∧ (sOoc ir (drvInp plan) j).targets.skip = 0 := by
    intro j; induction j with
    | zero => exact fun _ => ⟨e1, Nat.lt_of_lt_of_le hi L1.size, hskS⟩
    | succ j ih =>
      intro hj
      obtain ⟨x1, x2, x3⟩ := ih (by omega)
      have L := leaves_desc ir (drvInp plan).info (sOoc ir (drvInp plan) j) (drvInp plan).info.coldOocDescs[j]! (oocId ir (drvInp plan) j)
      have hSj := small_ooc h (i := j + 1) hj
      refine ⟨?_, Nat.lt_of_lt_of_le x2 L.size, by have := L.targets; exact (congrArg (·.skip) this).trans x3⟩
      rw [← x1]
      refine L.keep hSj.1 x3 i x2 fun hx => ?_
      rw [List.mem_singleton, oocId_toNat ir _ (fixedIds_lt h) hj] at hx
      have hj' : j < plan.coldOocDescs.size := hj
      have eB : fixedIds ir (drvInp plan) = ir.numSlots + 20 + plan.coldOocDescs.size := rfl
      omega
  obtain ⟨x1, x2, x3⟩ := k2 _ (Nat.le_refl _)
  obtain ⟨m1, m2⟩ := mid_tasks ir (drvInp plan) (sOoc ir (drvInp plan) plan.coldOocDescs.size)
  have m1' : (sMid ir (drvInp plan)).1.targetOffs = (sOoc ir (drvInp plan) plan.coldOocDescs.size).targetOffs := m1
  have iM : i < (sMid ir (drvInp plan)).1.targetOffs.size := by rw [m1']; exact x2
  have hno : ¬ StubId (sMid ir (drvInp plan)).1 i := fun hx => by
    have hx := (m2 i).mp hx
    have t1 : Tidy (sHot ir (drvInp plan)) (sDeopt ir (drvInp plan)) := by
      unfold sDeopt deoptPhase
      rw [← Array.foldl_toList]
      exact tidy_foldl _ (fun t a => tidy_tail ir _ a t) _ _
    have t2 := t1.trans (tidy_ooc ir (drvInp plan) (sDeopt ir (drvInp plan)) plan.coldOocDescs.size)
    rcases t2.stubs (small_ooc h (Nat.le_refl _)).1 hskH i hx with hy | hy
    · exact hp (.inl hy)
    · omega
  have hF : (sMid ir (drvInp plan)).1.targetOffs.size ≤ (sFault ir (drvInp plan)).targetOffs.size := by
    have w := restW ir (drvInp plan)
    rw [m1']; exact w.size
  exact ⟨Nat.lt_of_lt_of_le iM hF, by rw [stubs_keep h hB iM hno, m1', x1]⟩

end Final

#trjitt_verify_axioms leaves_hot
#trjitt_verify_axioms free_keep

end Trjitt.Backend.X64DriverTotal
