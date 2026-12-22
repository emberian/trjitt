import Trjitt.Backend.Arm64ColdCheck
import Trjitt.Backend.X64LiftedText

/-!
# Every unoptimized program passes the ARM64 checks

`planB_of_plain`: a program whose slots hold plain instructions passes the part of `arm64CoverB` about the program and its plan. The planner
makes one plain slice of each of its blocks. `stepperB_of_plain`: it passes the check of the cold stepper as well, the text behind an
indirect call included. What is left to evaluate is the emitted image and the size of the blocks.
-/

namespace Trjitt.Backend.Arm64PlainCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.ColdOp Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64CoverCheck Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64OpSimAlu (aluSlot trapFree)
open Trjitt.Backend.Arm64OpSimDiv (divSlot)
open Trjitt.Backend.Arm64OpSimFrame (bumpOf)
open Trjitt.Backend.X64ColdCompiled (TargetsOk)
open Trjitt.Backend.X64ColdBroke (coldTakes)
open Trjitt.Backend.X64CoverCheck (walkAll rangeAll)
open Trjitt.Backend.X64DriverTotal (drvInp)
open Trjitt.Backend.X64ReturnSites (MidOk back_split)
open Trjitt.Backend.X64PlannerCover (entryCode targets_size targets_at edge_none ofInsn_meta coldTakes_of_targetIrWf)

set_option autoImplicit false

/-! ## Checks that hold when their meaning does -/

theorem walkAll_complete {ir : PackedIrProg} {P : Nat → IrOpView → Bool} {e : Nat} : ∀ (n pc : Nat), e - pc < n →
    (∀ q, Strides ir pc q → q < e → P q (ir.getSlot q) = true) → walkAll ir P e n pc = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, pc, h, hp => by
    unfold walkAll
    split
    · rfl
    · have := (ir.getSlot pc).slotStride_pos
      rw [hp pc (.refl _) (by omega), Bool.true_and]
      exact walkAll_complete n _ (by omega) fun q h1 h2 => hp q (.step h1) h2

theorem rangeAll_complete {ir : PackedIrProg} {P : IrOpView → Bool} : ∀ (n pc : Nat), (∀ q, pc ≤ q → q < pc + n → P (ir.getSlot q) = true) →
    rangeAll ir P n pc = true
  | 0, _, _ => rfl
  | n + 1, pc, h => by
    unfold rangeAll
    rw [h pc (Nat.le_refl _) (by omega), Bool.true_and]
    exact rangeAll_complete n _ fun q h1 h2 => h q (by omega) (by omega)

/-! ## One slice a block -/

theorem tag_facts {t : UInt8} (h : t < 24) : (t == 24) = false ∧ (t == 25) = false ∧ (t == 26) = false ∧ (t == 27) = false ∧ ¬ t ≥ 29 := by
  have h1 : t.toNat < 24 := UInt8.lt_iff_toNat_lt.mp h
  refine ⟨?_, ?_, ?_, ?_, fun h2 => ?_⟩
  all_goals first
    | (refine beq_eq_false_iff_ne.mpr fun e => ?_; rw [e] at h1; exact absurd h1 (by decide))
    | (have h2 : 29 ≤ t.toNat := UInt8.le_iff_toNat_le.mp h2; omega)

/-- The scan for the end of a plain slice runs to the end of the block. -/
theorem plain_end {ir : PackedIrProg} (h : ∀ pc, IrOpView.byte0 (rawLoAt ir pc) < 24) (ep : Nat) (endPc : UInt32) : ∀ (fuel j : Nat) (cu : UInt32), ep ≤ j + fuel →
    ((buildPlainSliceLoop ir ep endPc fuel j cu) >>> 32).toUInt32 = endPc
  | 0, j, cu, hf => by
    unfold buildPlainSliceLoop
    rw [ite_eq_right (by omega)]
    exact unpack_hi _ _
  | n + 1, j, cu, hf => by
    unfold buildPlainSliceLoop
    split
    · obtain ⟨h1, h2, h3, h4, h5⟩ := tag_facts (h j)
      have := stride_lt ir j
      simp only [fastWinInfoRawCPS, h1, h2, h3, h4, h5, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact plain_end h ep endPc n _ _ (by omega)
    · exact unpack_hi _ _

theorem outer_done (ir : PackedIrProg) (e : UInt32) (n : Nat) (cu : UInt32) (xs : Array MachSlice) (d : UInt32) :
    buildSlicesOuterLoop ir e.toNat e n e.toNat cu xs d = (xs, d) := by
  cases n <;> simp [buildSlicesOuterLoop]

theorem outer_plain {ir : PackedIrProg} (h : ∀ pc, IrOpView.byte0 (rawLoAt ir pc) < 24) {s e : UInt32} (lt : s.toNat < e.toNat) (d : UInt32) :
    ∃ c, (buildSlicesOuterLoop ir e.toNat e (e.toNat - s.toNat) s.toNat 0 #[] d).1 = #[⟨s, e, 0, c, .plain⟩] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_facts (h s.toNat)
  have he := plain_end h e.toNat e (e.toNat - (s.toNat + rawStrideOf (rawLoAt ir s.toNat))) (s.toNat + rawStrideOf (rawLoAt ir s.toNat))
    (rawMaxCuOf (rawLoAt ir s.toNat)).toUInt32 (by omega)
  obtain ⟨n, hn⟩ : ∃ n, e.toNat - s.toNat = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hn]
  unfold buildSlicesOuterLoop
  simp only [lt, ↓reduceIte, pubkeySliceRaw?, fastWinInfoRawCPS, h1, h2, h3, h4, h5, decide_false, Bool.false_and, Bool.false_eq_true, Bool.or_false,
    he, outer_done, UInt32.ofNat_toNat]
  exact ⟨_, rfl⟩

section
variable {ir : PackedIrProg} {cfg : CfgSummary}

/-- **Each block of an unoptimized program is one plain slice.** -/
theorem one_slice (P : X64PlannerCover.Plain ir) (wf : PackedIrWf ir) : ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∃ c, b.slices = #[⟨b.startPc, b.endPc, 0, c, .plain⟩] := by
  have ht : ∀ pc, IrOpView.byte0 (rawLoAt (Reach.directView ir) pc) < 24 := fun pc => by
    have := P.tag wf pc
    rw [machSlotTag_eq_raw] at this
    exact UInt8.not_le.mp this
  rw [buildMachPlan_blocks]
  exact buildMachBlocksLoop_forall _ _ _ (fun b => ∃ c, b.slices = #[⟨b.startPc, b.endPc, 0, c, .plain⟩])
    (fun _ _ _ _ _ _ d hlt => outer_plain ht hlt d) _ _ _ _ _ _ (fun _ h => by cases h)

/-- No block shares a window check. -/
theorem edges_plain (ir : PackedIrProg) (bs : Array MachBlock) (h : ∀ i, i < bs.size → ∃ c, bs[i]!.slices = #[⟨bs[i]!.startPc, bs[i]!.endPc, 0, c, .plain⟩]) {i : Nat} (hi : i < bs.size) :
    (WindowEdges.plan ir bs)[i]! = (⟨.plain, false⟩ : WindowEdges.Entry) := by
  have key : ∃ f : Nat → Array WindowEdges.Entry → Array WindowEdges.Entry, (∀ out, f 0 out = out) ∧
      (∀ i out, f (i + 1) out = f i (out.set! i
        (let next := if i + 1 < bs.size then WindowEdges.edge? ir bs[i]! bs[i + 1]! out[i + 1]!.kind else none
         ⟨next.getD (WindowEdges.firstKind bs[i]!), next.isSome⟩))) ∧
      WindowEdges.plan ir bs = f bs.size (Array.replicate bs.size default) := ⟨_, fun _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨f, f0, fs, e⟩ := key
  rw [e]
  suffices ∀ n (out : Array WindowEdges.Entry), n ≤ bs.size → out.size = bs.size → (∀ j : Nat, n ≤ j → j < bs.size → out[j]! = (⟨.plain, false⟩ : WindowEdges.Entry)) →
      ∀ j : Nat, j < bs.size → (f n out)[j]! = (⟨.plain, false⟩ : WindowEdges.Entry) from
    this _ _ (Nat.le_refl _) (Array.size_replicate ..) (fun j h1 h2 => by omega) i hi
  intro n
  induction n with
  | zero => intro out _ _ h1 j hj; rw [f0]; exact h1 j (Nat.zero_le _) hj
  | succ n ih =>
    intro out hn hs h1 j hj
    rw [fs]
    obtain ⟨c, hc⟩ := h n (by omega)
    have hk : (bs[n]!.slices[0]!).kind = .plain := by rw [hc]; rfl
    have hnx : (if n + 1 < bs.size then WindowEdges.edge? ir bs[n]! bs[n + 1]! out[n + 1]!.kind else none) = none := by
      split
      · exact edge_none hk
      · rfl
    have hf : WindowEdges.firstKind bs[n]! = .plain := by unfold WindowEdges.firstKind; rw [hc]; rfl
    dsimp only
    rw [hnx, hf]
    refine ih _ (by omega) (by simp [hs]) (fun k h2 h3 => ?_) j hj
    by_cases e : n = k
    · subst e; exact getElem_bang_set_bang_self _ _ _ (by omega)
    · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact h1 k (by omega) h3

/-! ## The program and its plan -/

/-- Every instruction with admissible operands is a slot of the simulation. -/
theorem slotB_insn {F : Nat} (x : Insn) : slotB F (.ofInsn x) = true := by
  cases x with
  | alu64Imm op d imm =>
    show slotB F (.alu64Imm op d imm) = true
    unfold slotB aluSlot divSlot bumpOf
    dsimp only
    cases (d == 10) <;> cases op <;> rfl
  | alu64Reg op _ _ | alu32Imm op _ _ | alu32Reg op _ _ => cases op <;> rfl
  | _ => rfl

/-- The planner's entry of a leader is its block. -/
theorem tableB_of_targets {plan : MachPlan} (T : TargetsOk ir plan) : tableB ir plan = true := by
  have hsz := (targets_size plan).symm.trans T.size
  simp only [tableB, List.all_eq_true, List.mem_range]
  intro pc hpc
  cases hl : ir.isLeader pc with
  | false => rfl
  | true =>
    obtain ⟨id, hid, h1, h2, h3, -⟩ := T.leader pc hpc hl
    rw [ofPlan_headers_size] at hid
    rw [ofPlan_block _ id hid] at h3
    have h3 : plan.blocks[id]!.startPc.toNat = pc := h3
    rw [targets_at _ (by omega)] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    revert h1
    cases plan.callxTable[pc]! with
    | invalidTarget => intro h1; exact absurd (show 0 = id + 1 from h1) (by omega)
    | directLeader bid =>
      intro h1
      have h1 : bid.toNat + 1 = id + 1 := h1
      obtain rfl : bid.toNat = id := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hid, h3⟩
    | coldMidBlock q c => intro h1; have h1 : X64Stream.midBase + q.toNat = id + 1 := h1; omega

/-- Whole operations of a planned block of an unoptimized program are instructions. -/
theorem insn_at (wf : TargetIrWf ir) (P : X64PlannerCover.Plain ir) (F : Reach.HeadsWf ir) {b : MachBlock} (hb : b ∈ (buildMachPlan ir cfg).blocks.toList) {q : Nat}
    (h1 : Strides ir b.startPc.toNat q) (h2 : q < b.endPc.toNat) : ∃ x, ir.getSlot q = .ofInsn x := by
  have B := planned_bounds ir cfg wf.numSlots_lt _ hb
  have := B.le
  exact (P.slots q (by omega)).resolve_left (P.walk q (by omega) ((B.aligned F).trans h1))

/-- **An unoptimized program and its plan pass.** -/
theorem planB_of_plain (wf : TargetIrWf ir) (P : X64PlannerCover.Plain ir) (entry : (ir.getSlot ir.entryPc == .empty) = false)
    (table : CallxLive ir (buildMachPlan ir cfg) → TargetsOk ir (buildMachPlan ir cfg)) :
    planB ir (buildMachPlan ir cfg) = true := by
  have F := wf.heads entry
  have wf0 := wf.toPackedIrWf
  have mem : ∀ i, i < (buildMachPlan ir cfg).blocks.size → (buildMachPlan ir cfg).blocks[i]! ∈ (buildMachPlan ir cfg).blocks.toList := fun i hi => by
    rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList hi
  have one := fun i hi => one_slice P wf0 _ (mem i hi)
  simp only [planB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_true]
  refine ⟨⟨entry, ?_⟩, fun i hi => ?_⟩
  · by_cases hc : CallxLive ir (buildMachPlan ir cfg)
    · exact .inr (tableB_of_targets (table hc))
    · exact .inl (decide_eq_false hc)
  · obtain ⟨c, hc⟩ := one i hi
    have hw : walkAll ir (fun _ => slotB ir.cfg.stackFrameSize) (buildMachPlan ir cfg).blocks[i]!.endPc.toNat
        ((buildMachPlan ir cfg).blocks[i]!.endPc.toNat - (buildMachPlan ir cfg).blocks[i]!.startPc.toNat + 1) (buildMachPlan ir cfg).blocks[i]!.startPc.toNat = true :=
      walkAll_complete _ _ (Nat.lt_succ_self _) fun q h1 h2 => by
        have := (planned_bounds ir cfg wf.numSlots_lt _ (mem i hi)).le
        obtain ⟨x, e⟩ := insn_at wf P F (mem i hi) h1 h2
        rw [e]
        exact slotB_insn x
    simp only [blockB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    refine ⟨by rw [edges_plain ir _ one hi], fun k hk => ?_⟩
    have h0 : k = 0 := by rw [hc] at hk; exact Nat.lt_one_iff.mp hk
    subst h0
    have e : edgeSlice (buildMachPlan ir cfg) (WindowEdges.plan ir (buildMachPlan ir cfg).blocks) i 0 = ⟨(buildMachPlan ir cfg).blocks[i]!.startPc, (buildMachPlan ir cfg).blocks[i]!.endPc, 0, c, .plain⟩ := by
      unfold edgeSlice
      rw [edges_plain ir _ one hi, hc]; rfl
    rw [e]
    exact hw

/-! ## The cold stepper -/

/-- What the test for a pure block says of instructions: one slot, one unit, and all but the last touch neither memory nor the pc. -/
theorem pure_slots {F e : Nat} : ∀ (n pc : Nat), pc + n = e → isPureSingleSlotBlock.go ir e pc n = true →
    (∀ q, pc ≤ q → q < e → ir.getSlot q = .empty ∨ ∃ x, ir.getSlot q = .ofInsn x ∧ (IrOpView.ofInsn x).operandOk ir.version ir.numSlots q = true) →
    ∀ q, pc ≤ q → q < e → (ir.getSlot q).slotStride = 1 ∧ (ir.getSlot q).maxCu = 1 ∧ (q + 1 < e → innerB F (ir.getSlot q) = true)
  | 0, pc, he, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, he, h, ops => fun q h1 h2 => by
    unfold isPureSingleSlotBlock.go at h
    rw [ite_eq_right (by omega)] at h
    have next : isPureSingleSlotBlock.go ir e (pc + 1) n = true → pc ≠ q → _ := fun h hne =>
      pure_slots (F := F) n (pc + 1) (by omega) h (fun q a b => ops q (by omega) b) q (by omega) h2
    have last : (pc + 1 == e) = true → pc = q := fun h => by have := beq_iff_eq.mp h; omega
    dsimp only at h
    rcases ops pc (Nat.le_refl _) (by omega) with e0 | ⟨x, e0, ho⟩
    · rw [e0] at h; cases h
    · rw [e0] at h
      by_cases hq : pc = q
      · subst hq
        rw [e0]
        cases x with
        | alu64Imm op | alu64Reg op => cases op <;> first | cases h | exact ⟨rfl, rfl, fun _ => rfl⟩
        | alu32Imm op | alu32Reg op =>
          cases op <;> first | cases h | exact ⟨rfl, rfl, fun _ => rfl⟩ | (simp [IrOpView.ofInsn, IrOpView.operandOk, alu32OpOk] at ho)
        | endian => exact ⟨rfl, rfl, fun _ => rfl⟩
        | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | exit => exact ⟨rfl, rfl, fun hl => by have := beq_iff_eq.mp (show (pc + 1 == e) = true from h); omega⟩
        | _ => cases h
      · cases x with
        | alu64Imm op | alu64Reg op | alu32Imm op | alu32Reg op => cases op <;> first | cases h | exact next h hq
        | endian => exact next h hq
        | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | exit => exact absurd (last h) hq
        | _ => cases h

theorem unit_cost {e : Nat} : ∀ (n s : Nat), s + n = e → (∀ q, s ≤ q → q < e → (ir.getSlot q).slotStride = 1 ∧ (ir.getSlot q).maxCu = 1) → blockCuSum ir s e = n
  | 0, s, he, _ => blockCuSum_of_ge ir (by omega)
  | n + 1, s, he, h => by
    obtain ⟨h1, h2⟩ := h s (Nat.le_refl _) (by omega)
    rw [blockCuSum_of_lt ir (by omega), h1, h2, unit_cost n (s + 1) (by omega) fun q a b => h q (by omega) b, Nat.add_comm]

/-- Slots of one instruction are slots the cold path goes over. -/
theorem coldAll_unit : ∀ (n pc : Nat), (∀ q, pc ≤ q → q < pc + n → unitSlot (ir.getSlot q) = true) → X64CoverCheck.coldAll ir n pc = true
  | 0, _, _ => rfl
  | n + 1, pc, h => by
    unfold X64CoverCheck.coldAll X64CoverCheck.coldB
    rw [h pc (Nat.le_refl _) (by omega), coldAll_unit n (pc + 1) fun q a b => h q (by omega) (by omega)]; rfl

/-- **Every block of an unoptimized program is served when the guest cannot pay for it.** -/
theorem served_of_plain (wf : TargetIrWf ir) (P : X64PlannerCover.Plain ir) (F : Reach.HeadsWf ir) {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    servedB ir (buildMachPlan ir cfg) i = true := by
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have B := planned_bounds ir cfg wf.numSlots_lt _ hm
  have hle := B.le
  have hlt := B.lt
  have hn := wf.slots_lt
  have hcost := (buildMachPlan_cu_toNat ir cfg _ hm (by have := (buildMachPlan_blockCuSum_le ir cfg _ hm).2.2.2; omega)).1
  have insn := fun q => insn_at (q := q) wf P F hm
  have takes := coldTakes_of_targetIrWf wf.operands F B fun q h1 h2 => by
    obtain ⟨x, e⟩ := insn q h1 h2
    obtain ⟨-, m2, m3, m4, -⟩ := ofInsn_meta x
    rw [e]; exact ⟨m3, m4, m2⟩
  have hpos : 1 ≤ blockCuSum ir (buildMachPlan ir cfg).blocks[i]!.startPc.toNat (buildMachPlan ir cfg).blocks[i]!.endPc.toNat := by
    obtain ⟨x, e⟩ := insn _ (.refl _) hlt
    rw [blockCuSum_of_lt ir hlt, e, (ofInsn_meta x).2.1]; omega
  rw [← hcost] at takes hpos
  unfold servedB brokeB coldB
  dsimp only
  generalize (buildMachPlan ir cfg).blocks[i]! = b at *
  by_cases h1 : b.blockMaxCu.toNat = 1
  · rw [h1]; rfl
  have h1' : 1 < b.blockMaxCu.toNat := by omega
  cases hp : isPureSingleSlotBlock ir b.startPc.toNat b.endPc.toNat with
  | true =>
    have S := pure_slots (ir := ir) (F := ir.cfg.stackFrameSize) _ _ (by omega) hp fun q a c => (P.slots q (by omega)).imp_right fun ⟨x, e⟩ => ⟨x, e, by have := wf.operands q (by omega); rwa [e] at this⟩
    have hc : b.blockMaxCu.toNat = b.endPc.toNat - b.startPc.toNat := hcost.trans (unit_cost _ _ (by omega) fun q a c => ⟨(S q a c).1, (S q a c).2.1⟩)
    have hr : rangeAll ir (innerB ir.cfg.stackFrameSize) (b.endPc.toNat - b.startPc.toNat - 1) b.startPc.toNat = true := rangeAll_complete _ _ fun q a c => (S q a (by omega)).2.2 (by omega)
    rw [hr, decide_eq_true h1', beq_iff_eq.mpr hc]
    simp
  | false =>
    have hr : X64CoverCheck.coldAll ir (b.endPc.toNat - b.startPc.toNat) b.startPc.toNat = true := coldAll_unit _ _ fun q a c => by
      rcases P.slots q (by omega) with e | ⟨x, e⟩
      · rw [e]; rfl
      · rw [e]; cases x <;> rfl
    rw [hr, takes, decide_eq_true h1']
    simp

/-- What x86-64 asks of the text behind an indirect call is what ARM64 asks. -/
theorem textOk_of_mid {plan : MachPlan} (M : MidOk ir plan) : TextOk ir plan := by
  have hsz := (targets_size plan).symm.trans M.targets.size
  refine ⟨⟨hsz, M.small, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_⟩, fun pc hpc hc => (back_split (M.calls pc hpc hc)).1, fun pc hpc hl he i hi => ?_⟩
  · have h := M.targets.empty pc hpc hl he
    rw [targets_at _ (by omega)] at h
    revert h
    cases plan.callxTable[pc]! with
    | invalidTarget => exact fun _ => rfl
    | directLeader id => intro h; exact absurd (show id.toNat + 1 = 0 from h) (by omega)
    | coldMidBlock q c => intro h; exact absurd (show X64Stream.midBase + q.toNat = 0 from h) (by unfold X64Stream.midBase; omega)
  · have h := M.targets.interior pc hpc hl he
    rw [targets_at _ (by omega)] at h
    revert h
    cases plan.callxTable[pc]! with
    | invalidTarget => intro h; exact absurd (show 0 = X64Stream.midBase + pc from h) (by unfold X64Stream.midBase; omega)
    | directLeader id =>
      intro h
      have := id.toNat_lt
      exact absurd (show id.toNat + 1 = X64Stream.midBase + pc from h) (by unfold X64Stream.midBase; omega)
    | coldMidBlock q c => intro h; exact ⟨q, c, rfl, by have : X64Stream.midBase + q.toNat = X64Stream.midBase + pc := h; omega⟩
  · have h := M.words pc hpc hl he i hi
    unfold X64ReturnSites.wordB at h
    unfold textB
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    cases i with
    | callImm t =>
      have h : (decide (t < 2 ^ 32) && _) = true := h
      rw [Bool.and_eq_true] at h
      show (decide (t < 2 ^ 32) && afterB ir (pc + 1)) = true
      rw [h.1, (back_split h.2).1]; rfl
    | callReg r => exact (back_split h).1
    | _ => exact h

/-- The check of the text passes whenever its meaning holds. -/
theorem middleB_complete {plan : MachPlan} (h : CallxLive ir plan → TextOk ir plan) : middleB ir plan = true := by
  unfold middleB
  by_cases hc : CallxLive ir plan
  case neg => rw [decide_eq_false hc]; rfl
  case pos =>
    obtain ⟨⟨t1, t2, t3, t4⟩, h3, h4⟩ := h hc
    rw [decide_eq_true hc]
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨t1, t2, fun pc hpc => ?_⟩
    unfold Arm64Cold.midSlotB
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · split
      · rename_i e; exact h3 pc hpc (.inl ⟨_, e⟩)
      · rename_i e; exact h3 pc hpc (.inr ⟨_, e⟩)
      · rfl
    · cases hl : ir.isLeader pc with
      | true => rfl
      | false =>
        rw [Bool.false_or]
        cases he : ir.getSlot pc == .empty with
        | true => simp only [↓reduceIte]; rw [t3 pc hpc hl he]
        | false =>
          obtain ⟨q, c, e, hq⟩ := t4 pc hpc hl he
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          refine ⟨by rw [e]; exact beq_iff_eq.mpr hq, ?_⟩
          split
          · rename_i x hd; exact h4 pc hpc hl he x hd
          · rfl

/-- **The cold stepper serves every unoptimized program.** -/
theorem stepperB_of_plain (wf : TargetIrWf ir) (P : X64PlannerCover.Plain ir) (entry : (ir.getSlot ir.entryPc == .empty) = false)
    (mid : CallxLive ir (buildMachPlan ir cfg) → MidOk ir (buildMachPlan ir cfg)) : stepperB ir (buildMachPlan ir cfg) = true := by
  simp only [stepperB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨fun i hi => served_of_plain wf P (wf.heads entry) hi, middleB_complete fun hc => textOk_of_mid (mid hc)⟩

end

#trjitt_verify_axioms one_slice
#trjitt_verify_axioms planB_of_plain
#trjitt_verify_axioms stepperB_of_plain

end Trjitt.Backend.Arm64PlainCover
