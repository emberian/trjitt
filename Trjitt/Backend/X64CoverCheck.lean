import Trjitt.Backend.X64ColdBroke

/-!
# Which programs the simulation covers, as a computation

`coverB` decides, from the program and its plan, everything `compiledSim` asks of the blocks: their
alignment, their slots, and how their underfunded entries run. `covered_of_check` is its soundness.
-/

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.FrameGuest Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.ColdOp

/-! ## Slots -/

/-- An eight-byte frame access the vector plan leaves in memory. -/
def frameHomeB (xmm : X64Xmm.Plan) (pc : Nat) : MemWidth → Bool
  | .b8 => (X64Xmm.hint xmm pc).frame == 0
  | _ => true

/-- `SlotOk`, given that the operands are admissible. -/
def slotB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm _ d _ => wregOk d
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja ..
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .nop _ | .checkedWindow ..
  | .empty | .callImm _ | .callSyscall _ | .exit => true
  | .frameBump _ => !fast
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | _ => false

theorem fin_reg {d : Sbpf.Reg} (h : wregOk d = true) : ∃ f : Fin 10, d = f.val.toUInt8 := by
  have h' : d.toNat < 10 := by simpa [wregOk] using h
  exact ⟨⟨d.toNat, h'⟩, UInt8.toNat_inj.mp (by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show d.toNat < 256 by omega)])⟩

theorem frameHome_of {xmm : X64Xmm.Plan} {pc : Nat} {w : MemWidth} (h : frameHomeB xmm pc w = true) (d : Sbpf.Reg) (off : Int16) :
    FrameHome xmm pc (.fastFrameLoad w d off) ∧ FrameHome xmm pc (.fastFrameStoreReg w d off) := by
  cases w with
  | b8 => exact ⟨beq_iff_eq.mp h, beq_iff_eq.mp h⟩
  | _ => exact ⟨trivial, trivial⟩

theorem slotB_sound {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {ver : Version} {n pc : Nat} {op : IrOpView}
    (hw : op.operandOk ver n pc = true) (h : slotB fast F xmm pc op = true) : SlotOk fast F xmm pc op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | alu64Imm op d imm =>
    obtain ⟨f, rfl⟩ := fin_reg h
    rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h)) trivial)
  | alu32Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h)) trivial)
  | alu64Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := false) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
  | alu32Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := true) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
  | endian k d =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.run (.alu (.endian k f) (fun _ h => by cases h)) trivial)
  | lddw d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.alu (.lddw f imm) (fun _ h => by cases h)) trivial)
  | ldx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.ldx w f src off (lt11 hw.2)) trivial)
  | stx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.run (.stx w d src off (lt11 hw.1) (lt11 hw.2)) trivial)
  | stImm w d off imm => exact .op (.run (.stImm w d off imm (lt11 hw)) trivial)
  | ja off => exact .op (.ja off)
  | jcc64Imm c d off imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.imm64 c d off imm (lt11 hw.1)))
  | jcc32Imm c d off imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.imm32 c d off imm (lt11 hw.1)))
  | jcc64Reg c d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.reg64 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | jcc32Reg c d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.reg32 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | fusedCmpBranch w32 isImm op cond d src off a c =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hw
    obtain ⟨f, rfl⟩ := fin_reg h1
    exact .op (.fused w32 isImm op cond f src off a c h3 fun hi => lt11 (by rw [hi] at h2; exact h2))
  | nop c => exact .nop c
  | checkedWindow ws wr base mo span =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have h2 : ws.toNat < 2 := by simpa [winSlotOk] using hw.1
    refine .window ws wr base mo span ?_
    rcases (by omega : ws.toNat = 0 ∨ ws.toNat = 1) with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  | empty => exact .empty
  | callImm t => exact .call t
  | callSyscall hash => exact .syscall hash
  | exit => exact .exit
  | frameBump d => exact .bump d (by simpa [slotB] using h)
  | fastFrameLoad w d off =>
    simp only [slotB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.run (.frameLoad w f off h.1.1 h.1.2) (frameHome_of h.2 _ off).1)
  | fastFrameStoreReg w src off =>
    simp only [slotB, Bool.and_eq_true] at h
    exact .op (.run (.frameStoreReg w src off (lt11 hw) h.1.1 h.1.2) (frameHome_of h.2 _ off).2)
  | fastFrameStoreImm w off imm =>
    simp only [slotB, Bool.and_eq_true] at h
    exact .op (.run (.frameStoreImm w off imm h.1 h.2) trivial)
  | _ => cases h

/-! ## Heads -/

/-- One pass over the slots: a leader stands only where the walk from slot 0 does. -/
def headsGo (ir : PackedIrProg) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, pc, next =>
    if pc = next then headsGo ir n (pc + 1) (pc + (ir.getSlot pc).slotStride)
    else !(Reach.directView ir).isLeader pc && headsGo ir n (pc + 1) next

theorem headsGo_sound (ir : PackedIrProg) : ∀ (n pc next : Nat), headsGo ir n pc next = true → pc ≤ next → Strides ir 0 next →
    ∀ q, pc ≤ q → q < pc + n → hotLeader ir q → Strides ir 0 q
  | 0, _, _, _, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, next, h, hle, hs => fun q h1 h2 hl => by
    unfold headsGo at h
    split at h
    · rename_i e
      subst e
      by_cases hq : q = pc
      · rw [hq]; exact hs
      · have hp := (ir.getSlot pc).slotStride_pos
        exact headsGo_sound ir n (pc + 1) _ h (by omega) (hs.trans (.step (.refl _))) q (by omega) (by omega) hl
    · rename_i e
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hq : q = pc
      · rw [hq] at hl; exact absurd hl (by rw [hotLeader, h.1]; decide)
      · exact headsGo_sound ir n (pc + 1) next h.2 (by omega) hs q (by omega) (by omega) hl

def headsB (ir : PackedIrProg) : Bool :=
  decide ((ir.numSlots + 7) / 8 ≤ ir.leaders.bytes.size) && headsGo ir ir.numSlots 0 0

theorem headsB_sound {ir : PackedIrProg} (h : headsB ir = true) : HeadsWf ir := by
  simp only [headsB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun pc hpc hl => headsGo_sound ir _ 0 0 h.2 (Nat.le_refl _) (.refl _) pc (Nat.zero_le _) (by omega) hl⟩

/-! ## Blocks -/

/-- Every slot the walk from `pc` meets in front of `e` passes `P`. -/
def walkAll (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if e ≤ pc then true else P pc (ir.getSlot pc) && walkAll ir P e n (pc + (ir.getSlot pc).slotStride)

theorem walkAll_sound {ir : PackedIrProg} {P : Nat → IrOpView → Bool} {e : Nat} : ∀ (n pc : Nat), walkAll ir P e n pc = true →
    ∀ q, Strides ir pc q → q < e → P q (ir.getSlot q) = true
  | 0, _, h => by cases h
  | n + 1, pc, h => fun q hs hq => by
    unfold walkAll at h
    have hle := hs.le
    rw [ite_eq_right (by omega)] at h
    simp only [Bool.and_eq_true] at h
    cases hs with
    | refl => exact h.1
    | step hs => exact walkAll_sound n _ h.2 q hs hq

/-- The slots `[pc, pc + n)` pass `P`. -/
def rangeAll (ir : PackedIrProg) (P : IrOpView → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => P (ir.getSlot pc) && rangeAll ir P n (pc + 1)

theorem rangeAll_sound {ir : PackedIrProg} {P : IrOpView → Bool} : ∀ (n pc : Nat), rangeAll ir P n pc = true →
    ∀ q, pc ≤ q → q < pc + n → P (ir.getSlot q) = true
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · rw [hq]; exact h.1
    · exact rangeAll_sound n _ h.2 q (by omega) (by omega)

/-- One block of a covered program. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  clearAt ir (drvInp plan) i == 0 &&
  (LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
    (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i)).isNone &&
  ((drvInp plan).block i).slices.isEmpty &&
  walkAll ir (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) e (e - s + 1) s &&
  (decide (c ≤ 1) || isPureFixedSlotOocBlock ir s e || (rangeAll ir unitSlot (e - s) s && coldTakes ir s e c))

/-- **The check.** -/
def coverB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Bool :=
  headsB ir && (List.range plan.blocks.size).all (blockB ir plan fast)

/-- **A program that passes the check is covered**, underfunded entries included. -/
theorem covered_of_check {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} (wf : TargetIrWf ir)
    (canon : CanonicalPlanWf packedSemantics ir plan) (fits : DriverFits ir plan)
    (fixed : fast = true ∨ plan.hasSyscalls = true → Trjitt.Ir.FrameSafe ir) (h : coverB ir plan fast = true) :
    Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i := by
  simp only [coverB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have key : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i ∧ ColdOk ir plan i := by
    intro i hi
    have hb := h.2 i hi
    simp only [blockB, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    have hc := canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
    rw [← getElem!_pos _ i hi] at hc
    refine ⟨⟨beq_iff_eq.mp h1, Option.isNone_iff_eq_none.mp h2, h3, fun q hq hlt =>
      slotB_sound (wf.operands q (by omega)) (walkAll_sound _ _ h4 q hq hlt)⟩, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h5
    rcases h5 with (h5 | h5) | ⟨h5, h6⟩
    · exact .inl (.inl h5)
    · exact .inl (.inr h5)
    · exact .inr ⟨fun pc a b => rangeAll_sound _ _ h5 pc a (by omega), h6⟩
  exact ⟨⟨wf, canon, headsB_sound h.1, fits, fixed, fun i hi => (key i hi).1⟩, fun i hi => (key i hi).2⟩

#trjitt_verify_axioms slotB_sound
#trjitt_verify_axioms headsB_sound
#trjitt_verify_axioms covered_of_check

end Trjitt.Backend.X64CoverCheck
