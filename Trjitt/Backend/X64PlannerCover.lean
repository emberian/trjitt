import Trjitt.Backend.PlannedIr
import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64IdCount

/-!
# What the planner guarantees of every program

Call targets, and the slices as a partition of their block, for every plan `buildMachPlan` makes.
-/

namespace Trjitt.Backend.X64PlannerCover
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.PlannedIr (toUInt32_small tableWf)
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64ColdCompiled (TargetsOk)
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.ColdOp Trjitt.Backend.X64ProgramSim



/-! ## 2. The call targets -/

/-- The entry kinds of the call table, as the x86-64 layout numbers them. -/
def entryCode : CallxEntryKind → Nat
  | .invalidTarget => 0
  | .directLeader id => id.toNat + 1
  | .coldMidBlock pc _ => X64Stream.midBase + pc.toNat

theorem targets_size (plan : MachPlan) : (drvInp plan).targets.size = plan.callxTable.size := by
  show (Array.map _ plan.callxTable).size = _
  rw [Array.size_map]

theorem map_at {α : Type} [Inhabited α] (f : α → Nat) (t : Array α) {i : Nat} (h : i < t.size) : (t.map f)[i]! = f t[i]! := by
  rw [getElem!_pos _ i (by simpa using h), getElem!_pos t i h, Array.getElem_map]

theorem targets_at (plan : MachPlan) {pc : Nat} (h : pc < plan.callxTable.size) :
    (drvInp plan).targets[pc]! = entryCode plan.callxTable[pc]! := by
  refine (map_at _ plan.callxTable h).trans ?_
  cases plan.callxTable[pc]! <;> rfl

/-- **The call targets of a planned program**, when every leader is an operation and has a block. -/
theorem targetsOk_of_plan (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 31) (hcr : cfg.hasCallReg = true)
    (leads : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → (ir.getSlot pc == .empty) = false)
    (live : Reach.mask ir cfg = none) : TargetsOk ir (buildMachPlan ir cfg) := by
  have hn32 : ir.numSlots < 2 ^ 32 := by omega
  have hbs := planned_index_le ir cfg hir hn32
  obtain ⟨t1, t3, t4, t2⟩ := tableWf ir cfg hir hn hcr leads live
  refine ⟨(targets_size _).trans t1, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_, fun pc hpc hl => ?_⟩
  · obtain ⟨nx, e⟩ := t3 pc hpc hl he
    rw [targets_at _ (by omega), e]
    show X64Stream.midBase + pc.toUInt32.toNat = _
    rw [toUInt32_small (by omega)]
  · rw [targets_at _ (by omega), t4 pc hpc he]; rfl
  · obtain ⟨i, hi, hs, ht⟩ := t2 pc hpc hl
    have hh : i < (drvInp (buildMachPlan ir cfg)).headers.size := by rw [ofPlan_headers_size]; exact hi
    refine ⟨i, hh, ?_, ?_, ?_, ?_⟩
    · rw [targets_at _ (by omega), ht]
      show i.toUInt32.toNat + 1 = _
      rw [toUInt32_small (by omega)]
    · show i + 1 < 0x100000001; omega
    · rw [ofPlan_block _ i hi]; exact hs
    · show ((buildMachPlan ir cfg).blocks.map X64Stream.header)[i]!.startPc.toNat = pc
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, ← getElem!_pos _ i hi]; exact hs

/-! ## 3. Indirect calls -/

/-- **Every straight-line instruction with admissible operands has a word for the cold stepper.** -/
theorem encodes {ver : Version} {n pc : Nat} {i : Insn} (hw : (IrOpView.ofInsn i).operandOk ver n pc = true)
    (ht : (IrOpView.ofInsn i).isBlockTerminator = false) : ∃ w, encodeColdInsn ver i = some w := by
  cases i with
  | alu64Imm op => cases op <;> exact ⟨_, rfl⟩
  | alu64Reg op =>
    cases op <;> first | exact ⟨_, rfl⟩ | (simp [IrOpView.ofInsn, IrOpView.operandOk, alu64RegOpOk] at hw)
  | alu32Imm op =>
    cases op <;> first | exact ⟨_, rfl⟩ | (simp [IrOpView.ofInsn, IrOpView.operandOk, alu32OpOk] at hw)
  | alu32Reg op =>
    cases op <;> first | exact ⟨_, rfl⟩ | (simp [IrOpView.ofInsn, IrOpView.operandOk, alu32OpOk] at hw)
  | _ => first | exact ⟨_, rfl⟩ | cases ht

/-- A call, among the slots or in the text. -/
def CallAt (ir : PackedIrProg) (pc : Nat) : Prop :=
  (∃ t, ir.getSlot pc = .callImm t) ∨ (∃ r, ir.getSlot pc = .callReg r) ∨
    ∃ i, decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i ∧ ((∃ t, i = .callImm t) ∨ ∃ r, i = .callReg r)

/-- **`MidOk` for every planned program** whose indirect calls are not all dead code. `clean`: the vector plan keeps nothing over a call. -/
theorem midOk_of_plan {ir : PackedIrProg} {cfg : CfgSummary} (wf : TargetIrWf ir)
    (flags : CallFlagsWf ir { cfg with rpoOrder := #[] }) (entry : (ir.getSlot ir.entryPc == .empty) = false) (hx : CallxLive ir (buildMachPlan ir cfg))
    (clean : ∀ pc, pc < ir.numSlots → CallAt ir pc → pc + 1 = ir.numSlots ∨ (∃ id, id < (drvInp (buildMachPlan ir cfg)).headers.size ∧
      ((drvInp (buildMachPlan ir cfg)).block id).startPc.toNat = pc + 1) → certsAt ir (buildMachPlan ir cfg) (pc + 1) = []) : MidOk ir (buildMachPlan ir cfg) := by
  have hcr : cfg.hasCallReg = true := hx.1
  have live : Reach.mask ir cfg = none := hx.2
  have T : TextWf ir := wf.text (by obtain ⟨q, hq, r, hr⟩ := flags.callReg_iff.mp hcr; exact ⟨q, r, hq, hr⟩)
  have leads : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → (ir.getSlot pc == .empty) = false := fun pc h1 h2 => by
    have h := T.walk pc h1 ((wf.heads entry).leader h1 h2)
    cases ho : ir.getSlot pc <;> first | rfl | exact absurd ho h
  have hn := wf.slots_lt
  have TT := targetsOk_of_plan ir cfg wf.toPackedIrWf (by omega) hcr leads live
  have back : ∀ pc, pc < ir.numSlots → CallAt ir pc → afterB ir (pc + 1) = true → backB ir (certsAt ir (buildMachPlan ir cfg)) (pc + 1) = true :=
    fun pc h1 h2 h3 => by
      have h4 : (certsAt ir (buildMachPlan ir cfg) (pc + 1)).isEmpty = true := List.isEmpty_iff.mpr (clean pc h1 h2 (by
        simp only [afterB, Bool.or_eq_true, decide_eq_true_eq] at h3
        by_cases e : pc + 1 = ir.numSlots
        · exact .inl e
        · obtain ⟨t1, t2, t3, t4⟩ := TT
          obtain ⟨id, a, -, -, d, -⟩ := t4 (pc + 1) (by omega) (h3.resolve_left e)
          exact .inr ⟨id, a, d⟩))
      unfold backB
      simp only [h3, h4, Bool.and_true, Bool.or_true]
  refine ⟨TT, by have := planned_index_le ir cfg wf.toPackedIrWf (by omega); omega,
    fun pc hpc hc => back pc hpc (hc.imp id .inl) (T.calls pc hpc (by rcases hc with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)), fun pc hpc hl he i hi => ?_⟩
  obtain ⟨q, hq, r, hr⟩ := flags.callReg_iff.mp hcr
  have ho := wf.rawOps ⟨q, r, hq, hr⟩ pc i hpc hi
  have hf := T.words pc hpc he i hi
  unfold wordB
  rw [ho, Bool.true_and]
  cases i with
  | callSyscall h =>
    have hs : (buildMachPlan ir cfg).hasSyscalls = true := flags.syscalls_iff.mpr (T.sys pc hpc he h hi)
    show ((buildMachPlan ir cfg).hasSyscalls && afterB ir (pc + 1)) = true
    rw [hs, Bool.true_and]; exact hf
  | callImm t =>
    have hf : (decide (t < 2 ^ 32) && afterB ir (pc + 1)) = true := hf
    rw [Bool.and_eq_true] at hf
    show (decide (t < 2 ^ 32) && backB ir (certsAt ir (buildMachPlan ir cfg)) (pc + 1)) = true
    rw [hf.1, Bool.true_and]; exact back pc hpc (.inr (.inr ⟨_, hi, .inl ⟨t, rfl⟩⟩)) hf.2
  | callReg r => exact back pc hpc (.inr (.inr ⟨_, hi, .inr ⟨r, rfl⟩⟩)) hf
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact hf
  | exit => rfl
  | _ => obtain ⟨w, e⟩ := encodes ho rfl; dsimp only; rw [e]; rfl

/-! ## 4. The cold stepper takes every ordinary block -/

/-! ## 5. The slices of a block -/

theorem curun_sum {ir : PackedIrProg} {ep a b n : Nat} (h : CuRun ir ep a b n) : n = blockCuSum ir a b := by
  induction h with
  | refl => exact (blockCuSum_of_ge ir (Nat.le_refl _)).symm
  | @step a b n _ h ih =>
    have := h.le
    have := (ir.getSlot a).slotStride_pos
    rw [blockCuSum_of_lt ir (show a < b by omega), ih]

/-- A chain of slices from `cur` to the end of its block, in the layout's copy. -/
theorem chain_slicesOk {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool} {Q : Nat → IrOpView → Prop} {endPc : UInt32}
    (hE : ((drvInp plan).block i).endPc = endPc) (hM : ((drvInp plan).block i).blockMaxCu.toNat < 2 ^ 32) :
    ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
      (∀ sl, l.getLast? = some sl → sl.endPc = endPc) → (l = [] → cur = endPc.toNat) → Strides ir cur endPc.toNat →
      cu.toNat + blockCuSum ir cur endPc.toNat = ((drvInp plan).block i).blockMaxCu.toNat →
      (∀ sl ∈ l, SliceOk ir plan i fast Q (X64Stream.localSlice sl)) →
      SlicesOk ir plan i fast Q (l.map X64Stream.localSlice) cur cu.toNat := by
  intro cur cu l h
  induction h with
  | nil cur cu =>
    intro _ hn _ hc _
    have := hn rfl
    subst this
    rw [blockCuSum_of_ge ir (Nat.le_refl _), Nat.add_zero] at hc
    rw [hc, ← hE]; exact .nil
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hlast _ hstr hc hok
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    have hsum := curun_sum hrun
    have hsp := blockCuSum_split hstr hrun.strides hj'
    have hcu : (cu + sl.sliceCu).toNat = cu.toNat + n := by
      rw [UInt32.toNat_add, hn, toUInt32_small (by omega)]; omega
    have hR := ih (fun x hx => hlast x (by
        rw [List.getLast?_cons]; cases hr : rest.getLast? with
        | none => rw [hr] at hx; cases hx
        | some y => rw [hr] at hx; exact hx))
      (fun hr => by subst hr; exact congrArg UInt32.toNat (hlast sl rfl)) (by rw [hend]; exact hrun.strides.tail hstr hj')
      (by rw [hcu, hend]; omega) fun x hx => hok x (List.mem_cons_of_mem _ hx)
    have := SlicesOk.cons (plan := plan) (i := i) (fast := fast) (X64Stream.localSlice sl) (rest.map X64Stream.localSlice)
      (hok sl List.mem_cons_self) (show sl.startPc.toNat < sl.endPc.toNat by omega)
      (show sl.endPc.toNat ≤ _ by rw [hE]; omega) (show Strides ir sl.startPc.toNat sl.endPc.toNat by rw [hstart, hend]; exact hrun.strides)
      (show SlicesOk ir plan i fast Q _ sl.endPc.toNat (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) by
        rw [hcb, hstart, hend, ← hsum, ← hcu, ← hend]; exact hR)
    rw [show (X64Stream.localSlice sl).startPc.toNat = cur from hstart, show (X64Stream.localSlice sl).cuConsumedBefore = cu from hcb] at this
    exact this

/-- **The slices of a planned block partition it**: they follow one another over whole operations from its first slot to its last, and
    each records what is charged in front of it. What is left to show of a slice is what it contains. -/
theorem slices_partition_of_plan (ir : PackedIrProg) (cfg : CfgSummary) (wf : TargetIrWf ir) (F : Reach.HeadsWf ir) {fast : Bool}
    {Q : Nat → IrOpView → Prop} {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hne : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty = false)
    (ok : ∀ sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList, SliceOk ir (buildMachPlan ir cfg) i fast Q (X64Stream.localSlice sl)) :
    SlicesOk ir (buildMachPlan ir cfg) i fast Q ((drvInp (buildMachPlan ir cfg)).block i).slices.toList
      ((drvInp (buildMachPlan ir cfg)).block i).startPc.toNat 0 := by
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have S := buildMachPlan_blockSlices ir cfg _ hm
  have hn := wf.slots_lt
  have hle := (buildMachPlan_blockCuSum_le ir cfg _ hm).2.2.2
  have hcost := (buildMachPlan_cu_toNat ir cfg _ hm (by omega)).1
  have eb := ofPlan_block (buildMachPlan ir cfg) i hi
  have es : ((drvInp (buildMachPlan ir cfg)).block i).slices.toList = (buildMachPlan ir cfg).blocks[i]!.slices.toList.map X64Stream.localSlice := by
    rw [eb] at hne ⊢
    rcases compactSlices_cases (buildMachPlan ir cfg).blocks[i]!.startPc (buildMachPlan ir cfg).blocks[i]!.endPc
      ((buildMachPlan ir cfg).blocks[i]!.slices.map X64Stream.localSlice) with h | ⟨h, -⟩
    · show (X64Stream.compactSlices _ _ _).toList = _
      rw [h, Array.toList_map]
    · change (X64Stream.compactSlices _ _ _).isEmpty = false at hne
      rw [h] at hne; cases hne
  rw [es]
  have := chain_slicesOk (plan := buildMachPlan ir cfg) (i := i) (fast := fast) (Q := Q) (by rw [eb]; rfl) (UInt32.toNat_lt _) S.chain S.last
    (fun h => absurd h S.nonempty) (B.strides F wf.operands) (by rw [eb, localBlock_blockMaxCu, hcost, UInt32.toNat_zero, Nat.zero_add]) ok
  rw [UInt32.toNat_zero] at this
  rw [eb, localBlock_startPc]; exact this

#trjitt_verify_axioms targetsOk_of_plan
#trjitt_verify_axioms midOk_of_plan
#trjitt_verify_axioms slices_partition_of_plan

end Trjitt.Backend.X64PlannerCover
