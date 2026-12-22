import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64IdCount

/-!
# What the planner guarantees of every program

`X64CoverCheck.coverB` evaluates, program by program, what the simulation asks of a plan. This file proves the parts that hold of
every plan `buildMachPlan` makes.
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64ColdCompiled (TargetsOk)
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ColdBroke Trjitt.Backend.ColdOp Trjitt.Backend.X64ProgramSim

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
  have S : Scan (Reach.directView ir) ir.numSlots (directBounds (Reach.directView ir) cfg).blockStart
      (directBounds (Reach.directView ir) cfg).blockEnd :=
    scan_loop (Reach.directView ir) hn ir.numSlots 0 #[] #[] (Nat.zero_add _)
      ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.succ_ne_zero _)⟩
  have hm : pc.toUInt32 ∈ (directBounds (Reach.directView ir) cfg).blockStart :=
    bounds_mem (Reach.directView ir) hl ir.numSlots 0 #[] #[] (by omega) (.inl (Nat.zero_le _))
  obtain ⟨k, hk1, he⟩ := Array.mem_iff_getElem.mp hm
  have hs : (directBounds (Reach.directView ir) cfg).blockStart[k]!.toNat = pc := by
    rw [getElem!_pos _ k hk1, he]; exact toUInt32_small (by omega)
  have hb : pc < (directBounds (Reach.directView ir) cfg).blockEnd[k]!.toNat ∧
      (directBounds (Reach.directView ir) cfg).blockEnd[k]!.toNat ≤ ir.numSlots := by
    by_cases h1 : k + 1 < (directBounds (Reach.directView ir) cfg).blockStart.size
    · obtain ⟨m1, m2, -⟩ := S.mid k h1
      have := (S.below (k + 1) h1).1
      rw [m1, ← hs]; exact ⟨m2, Nat.le_of_lt this⟩
    · rw [(S.last k (by omega)).1]; exact ⟨hpc, Nat.le_refl _⟩
  obtain ⟨b, hb1, hb2⟩ := buildMachPlan_keeps ir cfg pc hk hl k (by have := S.size; omega) hs hb.1 hb.2
  obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb1)
  exact ⟨i, hi, by rw [getElem!_pos _ i hi, e]; exact hb2⟩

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

/-- **The call targets of a planned program**, when every leader is an operation and has a block. -/
theorem targetsOk_of_plan (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 31) (hcr : cfg.hasCallReg = true)
    (leads : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → (ir.getSlot pc == .empty) = false)
    (live : Reach.mask ir cfg = none) : TargetsOk ir (buildMachPlan ir cfg) := by
  have h0 : 0 < ir.numSlots := by have := hir.entryLt; omega
  have hn32 : ir.numSlots < 2 ^ 32 := by omega
  have hbs := (planned_sizes ir cfg hir hn32).1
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
  refine ⟨(targets_size _).trans t1, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_, fun pc hpc hl => ?_⟩
  · obtain ⟨nx, e⟩ := t3 pc hpc hl he
    rw [targets_at _ (by omega), e]
    show X64Stream.midBase + pc.toUInt32.toNat = _
    rw [toUInt32_small (by omega)]
  · rw [targets_at _ (by omega), t4 pc hpc he]; rfl
  · obtain ⟨i, hi, hs⟩ := leader_block ir cfg hn32 hpc (Reach.directView_keeps ir pc hl) (by rw [live]; rfl)
    have hh : i < (drvInp (buildMachPlan ir cfg)).headers.size := by rw [ofPlan_headers_size]; exact hi
    refine ⟨i, hh, ?_, ?_, ?_, ?_⟩
    · rw [targets_at _ (by omega), ← hs, t2 i hi (by rw [hs]; exact hl) (by rw [hs]; exact leads pc hpc hl)]
      show i.toUInt32.toNat + 1 = _
      rw [toUInt32_small (by omega)]
    · show i + 1 < 0x100000001; omega
    · rw [ofPlan_block _ i hi]; exact hs
    · show ((buildMachPlan ir cfg).blocks.map X64Stream.header)[i]!.startPc.toNat = pc
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, ← getElem!_pos _ i hi]; exact hs

/-! ## 3. Indirect calls -/

/-- An instruction of the program's text that ends a block is followed by a leader, and a branch does not go in front of slot 0. -/
def flowB (ir : PackedIrProg) (pc : Nat) : Insn → Bool
  | .ja d | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => decide (0 ≤ (pc : Int) + 1 + d.toInt)
  | .callImm t => decide (t < 2 ^ 32) && afterB ir (pc + 1)
  | .callReg _ | .callSyscall _ => afterB ir (pc + 1)
  | _ => true

/-- **What an indirect call relies on beyond `TargetIrWf`.** It may land in the middle of a block, where the guest runs the program's
    text and hands over to compiled code at the next leader. So the text and the leaders have to fit the slots. -/
structure TextWf (ir : PackedIrProg) : Prop where
  /-- Leaders are operations. -/
  leads : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → (ir.getSlot pc == .empty) = false
  /-- A call returns to a leader. -/
  calls : ∀ pc, pc < ir.numSlots → ((∃ t, ir.getSlot pc = .callImm t) ∨ ∃ r, ir.getSlot pc = .callReg r) → afterB ir (pc + 1) = true
  words : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∀ i,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i → flowB ir pc i = true
  /-- A syscall in the text is one of the slots, too. -/
  sys   : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∀ h,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok (.callSyscall h) → ∃ q < ir.numSlots, ∃ h', ir.getSlot q = .callSyscall h'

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

/-- **`MidOk` for every planned program** whose text fits its slots and whose indirect calls are not dead code. `clean`: the vector plan
    keeps nothing over a call. -/
theorem midOk_of_plan {ir : PackedIrProg} {cfg : CfgSummary} (wf : TargetIrWf ir) (flags : CallFlagsWf ir cfg) (T : TextWf ir)
    (hcr : cfg.hasCallReg = true) (live : Reach.mask ir cfg = none)
    (clean : ∀ pc, pc < ir.numSlots → CallAt ir pc → certsAt ir (buildMachPlan ir cfg) (pc + 1) = []) : MidOk ir (buildMachPlan ir cfg) := by
  have hn := wf.slots_lt
  have back : ∀ pc, pc < ir.numSlots → CallAt ir pc → afterB ir (pc + 1) = true → backB ir (certTable ir (buildMachPlan ir cfg)) (pc + 1) = true :=
    fun pc h1 h2 h3 => by
      have h4 : ((certTable ir (buildMachPlan ir cfg)).getD (pc + 1) []).isEmpty = true := List.isEmpty_iff.mpr (clean pc h1 h2)
      unfold backB
      simp only [h3, h4, Bool.and_true, Bool.or_true]
  refine ⟨targetsOk_of_plan ir cfg wf.toPackedIrWf (by omega) hcr T.leads live, by omega,
    fun pc hpc hc => back pc hpc (hc.imp id .inl) (T.calls pc hpc hc), fun pc hpc hl he i hi => ?_⟩
  obtain ⟨q, hq, r, hr⟩ := flags.callReg_iff.mp hcr
  have ho := wf.rawOps ⟨q, r, hq, hr⟩ pc i hpc hi
  have hf := T.words pc hpc hl he i hi
  unfold wordB
  rw [ho, Bool.true_and]
  cases i with
  | callSyscall h =>
    have hs : (buildMachPlan ir cfg).hasSyscalls = true := flags.syscalls_iff.mpr (T.sys pc hpc hl he h hi)
    show ((buildMachPlan ir cfg).hasSyscalls && afterB ir (pc + 1)) = true
    rw [hs, Bool.true_and]; exact hf
  | callImm t =>
    have hf : (decide (t < 2 ^ 32) && afterB ir (pc + 1)) = true := hf
    rw [Bool.and_eq_true] at hf
    show (decide (t < 2 ^ 32) && backB ir (certTable ir (buildMachPlan ir cfg)) (pc + 1)) = true
    rw [hf.1, Bool.true_and]; exact back pc hpc (.inr (.inr ⟨_, hi, .inl ⟨t, rfl⟩⟩)) hf.2
  | callReg r => exact back pc hpc (.inr (.inr ⟨_, hi, .inr ⟨r, rfl⟩⟩)) hf
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact hf
  | exit => rfl
  | _ => obtain ⟨w, e⟩ := encodes ho rfl; dsimp only; rw [e]; rfl

/-- The check of indirect calls passes whenever its meaning holds. -/
theorem midB_complete {ir : PackedIrProg} {plan : MachPlan} (h : plan.hasCallReg = true → MidOk ir plan) : midB ir plan (certTable ir plan) = true := by
  unfold midB
  cases hc : plan.hasCallReg with
  | false => rfl
  | true =>
    obtain ⟨⟨t1, t2, t3, t4⟩, h2, h3, h4⟩ := h hc
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨h2, t1, fun pc hpc => ?_⟩
    unfold midSlotB
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · split
      · rename_i e; exact h3 pc hpc (.inl ⟨_, e⟩)
      · rename_i e; exact h3 pc hpc (.inr ⟨_, e⟩)
      · rfl
    · cases hl : ir.isLeader pc with
      | true =>
        obtain ⟨id, a, b, c, d, e⟩ := t4 pc hpc hl
        simp only [↓reduceIte, b, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by omega, a, c, d, e⟩
      | false =>
        cases he : ir.getSlot pc == .empty with
        | true => simp [t3 pc hpc hl he]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, t2 pc hpc hl he, beq_self_eq_true, Bool.true_and]
          split
          · rename_i i hi; exact h4 pc hpc hl he i hi
          · rfl

/-! ## 4. The cold stepper takes every ordinary block -/

/-- **Every one-unit slot that hands on has a word for the cold stepper**: all but an empty slot and a `nop` of several units. -/
theorem decode_takes {ir : PackedIrProg} {pc : Nat} (hpc : pc < ir.numSlots) (hw : (ir.getSlot pc).operandOk ir.version ir.numSlots pc = true)
    (hu : unitSlot (ir.getSlot pc) = true) (ht : (ir.getSlot pc).isBlockTerminator = false) (he : ir.getSlot pc ≠ .empty)
    (hc : (ir.getSlot pc).maxCu = 1) : ∃ w, decodeColdIrSlot ir pc false = .ok ((ir.getSlot pc).slotStride, some w) := by
  have go : ∀ i : Insn, (IrOpView.ofInsn i).operandOk ir.version ir.numSlots pc = true → (IrOpView.ofInsn i).isBlockTerminator = false →
      ∃ w, encodeColdInsn ir.version i = some w := fun i h1 h2 => encodes h1 h2
  have h16 : ∀ o : Int16, ((Int16.ofInt o.toInt).toInt == o.toInt) = true := fun o => by rw [Int16.ofInt_toInt]; exact beq_self_eq_true _
  unfold decodeColdIrSlot
  rw [ite_eq_right (by omega)]
  revert hw hu ht he hc
  generalize ir.getSlot pc = op
  intro hw hu ht he hc
  cases op with
  | empty => exact absurd rfl he
  | alu64Imm a d i => obtain ⟨w, e⟩ := go (.alu64Imm a d i) hw ht; exact ⟨w, by dsimp only; rw [e]⟩
  | alu64Reg a d r => obtain ⟨w, e⟩ := go (.alu64Reg a d r) hw ht; exact ⟨w, by dsimp only; rw [e]⟩
  | alu32Imm a d i => obtain ⟨w, e⟩ := go (.alu32Imm a d i) hw ht; exact ⟨w, by dsimp only; rw [e]⟩
  | alu32Reg a d r => obtain ⟨w, e⟩ := go (.alu32Reg a d r) hw ht; exact ⟨w, by dsimp only; rw [e]⟩
  | nop c =>
    have : c ≤ 1 := by
      change (if c == 0 then 1 else c.toNat) = 1 at hc
      split at hc
      · rename_i h; rw [beq_iff_eq.mp h]; decide
      · rw [UInt8.le_iff_toNat_le]; exact Nat.le_of_eq hc
    exact ⟨_, by dsimp only; rw [ite_eq_left this]⟩
  | fastWinLoad ws w d b o δ => exact ⟨_, by dsimp only; rw [ite_eq_left (h16 o)]; rfl⟩
  | fastWinStoreReg ws w b r o δ => exact ⟨_, by dsimp only; rw [ite_eq_left (h16 o)]; rfl⟩
  | fastWinStoreImm ws w b o δ i => exact ⟨_, by dsimp only; rw [ite_eq_left (h16 o)]; rfl⟩
  | _ => first | exact ⟨_, rfl⟩ | cases ht | cases hu

/-- The pool takes a run of one-unit operations that hand on, whatever the last one is. -/
theorem takes_run (ir : PackedIrProg) {e cost : Nat} (hcost : 0 < cost) : ∀ (fuel : Nat) (p : ColdPool) (pc count : Nat), Strides ir pc e → pc < e →
    e - pc < fuel → count + blockCuSum ir pc e = cost →
    (∀ q, Strides ir pc q → q < e → (ir.getSlot q).maxCu = 1 ∧
      (q + (ir.getSlot q).slotStride < e → ∃ w, decodeColdIrSlot ir q false = .ok ((ir.getSlot q).slotStride, some w)) ∧
      ∃ x, decodeColdIrSlot ir q false = .ok ((ir.getSlot q).slotStride, x)) →
    (ColdPool.appendRun.go ir e cost p pc count fuel).2 = true
  | 0, _, _, _, _, _, hf, _, _ => by omega
  | fuel + 1, p, pc, count, hs, hlt, hf, hc, hq => by
    obtain ⟨m, a, x, b⟩ := hq pc (.refl _) hlt
    have hpos := (ir.getSlot pc).slotStride_pos
    rw [blockCuSum_of_lt ir hlt, m] at hc
    rw [ColdPool.appendRun.go, ite_eq_right (by omega)]
    simp only [inline, b]
    have hs' : Strides ir (pc + (ir.getSlot pc).slotStride) e := by
      cases hs with
      | refl => omega
      | step h => exact h
    by_cases he : pc + (ir.getSlot pc).slotStride = e
    · rw [blockCuSum_of_ge ir (Nat.le_of_eq he.symm)] at hc
      have h1 : (cost != 0 && pc + (ir.getSlot pc).slotStride == e) = true := by simp [he]; omega
      rw [ite_eq_left h1]
      have h2 : (count + 1 == cost && (ir.getSlot pc).maxCu == 1) = true := by simp [m]; omega
      rw [ite_eq_left h2]
    · have h1 : ¬ (cost != 0 && pc + (ir.getSlot pc).slotStride == e) = true := by simp [he]
      rw [ite_eq_right h1]
      have hlt' : pc + (ir.getSlot pc).slotStride < e := by have := hs'.le; omega
      obtain ⟨w, hw⟩ := a hlt'
      rw [b] at hw
      injection hw with hw
      injection hw with _ hw
      subst hw
      obtain ⟨w, lit⟩ := w
      exact takes_run ir hcost fuel _ _ _ hs' hlt' (by omega) (by omega) fun q h1 h2 => hq q (.step h1) h2

/-- **The cold stepper takes a block** of one-unit operations. -/
theorem coldTakes_of_targetIrWf {ir : PackedIrProg} (wf : OperandWf ir) (F : Reach.HeadsWf ir) {s e : Nat} (B : Bounds ir s e)
    (unit : ∀ q, Strides ir s q → q < e → unitSlot (ir.getSlot q) = true ∧ ir.getSlot q ≠ .empty ∧ (ir.getSlot q).maxCu = 1) :
    coldTakes ir s e (blockCuSum ir s e) = true := by
  have hs := B.strides F wf
  have hlt := B.lt
  have hle := B.le
  have hpos : 0 < blockCuSum ir s e := by rw [blockCuSum_of_lt ir hlt, (unit s (.refl _) hlt).2.2]; omega
  refine takes_run ir hpos _ _ _ _ hs hlt (Nat.lt_succ_self _) (Nat.zero_add _) fun q h1 h2 => ?_
  obtain ⟨u1, u2, u3⟩ := unit q h1 h2
  have hw := wf q (by omega)
  cases ht : (ir.getSlot q).isBlockTerminator with
  | false =>
    obtain ⟨w, h⟩ := decode_takes (by omega) hw u1 ht u2 u3
    exact ⟨u3, fun _ => ⟨w, h⟩, _, h⟩
  | true =>
    refine ⟨u3, fun h => absurd (B.ends F wf h1 h2 ht) (by omega), ?_⟩
    unfold decodeColdIrSlot
    rw [ite_eq_right (by omega)]
    revert ht u1
    cases ir.getSlot q <;> intro u1 ht <;> first | (cases u1; done) | (cases ht; done) | exact ⟨_, rfl⟩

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
#trjitt_verify_axioms midB_complete
#trjitt_verify_axioms coldTakes_of_targetIrWf
#trjitt_verify_axioms slices_partition_of_plan

end Trjitt.Backend.X64PlannerCover
