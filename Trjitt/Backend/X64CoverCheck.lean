import Trjitt.Backend.X64ColdBroke
import Trjitt.Backend.X64WindowGuard

/-!
# Which programs the simulation covers, as a computation

`coverB` decides, from the program and its plan, everything `compiledSim` asks of the blocks: their slots, and
how their underfunded entries run. `covered_of_check` is its soundness.
-/

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.FrameGuest Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.ColdOp
open Trjitt.Backend.X64OpSimRegMacro Trjitt.Emit.ConstDiv
open Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit Trjitt.Backend.X64ReturnSites

/-! ## Slots -/

/-- An eight-byte frame access the vector plan leaves in memory. -/
def frameHomeB (xmm : X64Xmm.Plan) (pc : Nat) : MemWidth → Bool
  | .b8 => (X64Xmm.hint xmm pc).frame == 0
  | _ => true

/-- `MacroSlot`. -/
def fixedB : IrOpView → Bool
  | .macroOp .leaImm64 _ ct ca d s _ _ _ _ => wregOk d && (rregOk s && decide (decodeMacroCu ca ≤ decodeMacroCu ct))
  | .macroOp .zextShift64 _ ct ca d s _ _ a _ | .macroOp .sextShift64 _ ct ca d s _ _ a _ =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && ((a == 8 || a == 16) || a == 32)))
  | .macroOp .ubfx64 _ ct ca d s _ _ a w =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && (decide (a.toNat < 64) && (decide (0 < w.toNat) && decide (w.toNat < 64)))))
  | _ => false

/-- A quotient by a constant the emitter has a plan for. -/
def udivB : IrOpView → Bool
  | .macroOp .constUdiv64 _ ct ca d _ _ _ a b => wregOk d && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && (a &&& 1 == 0 &&
      (chooseUdiv64Magic (if ((a >>> 1) &&& 1) == 1 then b.toUInt64 else sext32To64 (Int32.ofUInt32 b))).isSome))
  | _ => false

/-- A macro whose price depends on a comparison (`ForkSlot`). -/
def forkB : IrOpView → Bool
  | .macroOp .csel64 _ _ _ d l t f a0 _ => wregOk d && (wregOk l && (wregOk t && (wregOk f &&
      (((a0 >>> 8) &&& 1) == 1 || decide ((a0 >>> 16).toUInt8.toNat < 10)))))
  | .macroOp .boolCset64 _ _ _ d l r _ _ _ | .macroOp .uMin64 _ _ _ d l r _ _ _ | .macroOp .uMax64 _ _ _ d l r _ _ _ =>
    wregOk d && (wregOk l && wregOk r)
  | _ => false

/-- `SlotOk`, given that the operands are admissible. -/
def slotB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d || (!fast && (op == .add && d == 10))
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja ..
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .nop _ | .checkedWindow ..
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | .frameBump _ => !fast
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | op => fixedB op || (udivB op || forkB op)

theorem fin_reg {d : Sbpf.Reg} (h : wregOk d = true) : ∃ f : Fin 10, d = f.val.toUInt8 := by
  have h' : d.toNat < 10 := by simpa [wregOk] using h
  exact ⟨⟨d.toNat, h'⟩, UInt8.toNat_inj.mp (by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show d.toNat < 256 by omega)])⟩

theorem forkB_sound {op : IrOpView} (h : forkB op = true) : X64OpSimMacro.ForkSlot op := by
  unfold forkB at h
  split at h <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨l, rfl⟩ := fin_reg h2; obtain ⟨t, rfl⟩ := fin_reg h3; obtain ⟨f, rfl⟩ := fin_reg h4
    exact .csel _ _ _ d l t f _ _ h5
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨l, rfl⟩ := fin_reg h2; obtain ⟨r, rfl⟩ := fin_reg h3
    exact .cset _ _ _ d l r _ _ _
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨l, rfl⟩ := fin_reg h2; obtain ⟨r, rfl⟩ := fin_reg h3
    exact .min _ _ _ d l r _ _ _
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨l, rfl⟩ := fin_reg h2; obtain ⟨r, rfl⟩ := fin_reg h3
    exact .max _ _ _ d l r _ _ _

theorem fixedB_sound {op : IrOpView} (h : fixedB op = true) : MacroSlot op := by
  unfold fixedB at h
  split at h <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1
    rename_i s _ _ _ _
    by_cases hs : s.toNat < 10
    · obtain ⟨s', rfl⟩ := fin_reg (d := s) (by simpa [wregOk] using hs)
      exact .lea _ _ _ d s' _ _ _ _ h3
    · obtain rfl : s = 10 := UInt8.toNat_inj.mp (by have : s.toNat < 11 := by simpa [rregOk] using h2
                                                    show s.toNat = 10; omega)
      exact .lea10 _ _ _ d _ _ _ _ h3
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨s, rfl⟩ := fin_reg h2
    exact .zext _ _ _ d s _ _ _ _ h3 (or_assoc.mp h4)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨s, rfl⟩ := fin_reg h2
    exact .sext _ _ _ d s _ _ _ _ h3 (or_assoc.mp h4)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨s, rfl⟩ := fin_reg h2
    exact .ubfx _ _ _ d s _ _ _ _ h3 h4 h5 h6

theorem udivB_sound {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : udivB op = true) : SlotOk fast F xmm pc op := by
  unfold udivB at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1
    obtain ⟨pl, hp⟩ := Option.isSome_iff_exists.mp h4
    exact .udiv _ _ _ d _ _ _ _ _ pl (beq_iff_eq.mp h3) hp h2
  · cases h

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
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    case inr =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨hf, ho, rfl⟩ := h
      cases op <;> first | exact .addFrame imm hf | cases ho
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
  | callReg r => exact .callReg r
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
  | macroOp => 
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact .fusedOp (fixedB_sound h)
    · rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact udivB_sound h
      · exact .fork (forkB_sound h)
  | _ => cases h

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

/-- `MacroIn`: slot `q` is one instruction, or a macro that is its words and ends in front of `e`. -/
def wholeB (ir : PackedIrProg) (e q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || match X64ColdMacro.macroToks ir q with
    | some toks => decide (q + toks.length ≤ e)
    | none => false

theorem wholeB_sound {ir : PackedIrProg} {e q : Nat} (hw : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots) (h : wholeB ir e q = true) :
    X64ColdMacro.MacroIn ir e q := by
  unfold wholeB at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .inl h
  · split at h
    · rename_i toks ht
      exact .inr ⟨toks, X64ColdMacro.macro_sound hw wf hq ht, of_decide_eq_true h⟩
    · cases h

def wholeAll (ir : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => wholeB ir e pc && wholeAll ir e n (pc + 1)

theorem wholeAll_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) {e : Nat} (hn : e ≤ ir.numSlots) : ∀ (n pc : Nat),
    wholeAll ir e n pc = true → ∀ q, pc ≤ q → q < pc + n → q < e → X64ColdMacro.MacroIn ir e q
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 h3 => by
    simp only [wholeAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · subst hq; exact wholeB_sound hw wf (by omega) h.1
    · exact wholeAll_sound hw wf hn n _ h.2 q (by omega) (by omega) h3

/-- `ColdSlot`: a slot the cold path of a block goes over. -/
def coldB (ir : PackedIrProg) (q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || ((X64ColdMacro.macroToks ir q).isSome || (X64ColdMacro.fusedTok ir q).isSome)

def coldAll (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => coldB ir pc && coldAll ir n (pc + 1)

theorem coldAll_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) {e : Nat} (hn : e ≤ ir.numSlots) : ∀ (n pc : Nat),
    coldAll ir n pc = true → ∀ q, pc ≤ q → q < pc + n ∧ q < e → X64ColdMacro.ColdSlot ir q
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    simp only [coldAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · subst hq
      rcases Bool.or_eq_true _ _ |>.mp h.1 with h | h
      · exact .inl h
      · rcases Bool.or_eq_true _ _ |>.mp h with h | h
        · obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp h
          exact .inr (.inl ⟨toks, X64ColdMacro.macro_sound hw wf (by omega) ht⟩)
        · obtain ⟨tok, ht⟩ := Option.isSome_iff_exists.mp h
          exact .inr (.inr ⟨tok, X64ColdMacro.fused_sound wf (by omega) ht⟩)
    · exact coldAll_sound hw wf hn n _ h.2 q (by omega) (by omega)

/-- The walk from `pc` lands on `e`, and every slot it meets passes `P`. -/
def walkTo (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if pc = e then true else decide (pc < e) && (P pc (ir.getSlot pc) && walkTo ir P e n (pc + (ir.getSlot pc).slotStride))

theorem walkTo_sound {ir : PackedIrProg} {P : Nat → IrOpView → Bool} {e : Nat} : ∀ (n pc : Nat), walkTo ir P e n pc = true →
    Strides ir pc e ∧ ∀ q, Strides ir pc q → q < e → P q (ir.getSlot q) = true
  | 0, _, h => by cases h
  | n + 1, pc, h => by
    unfold walkTo at h
    by_cases he : pc = e
    · subst he
      exact ⟨.refl _, fun q hq hlt => by have := hq.le; omega⟩
    · rw [ite_eq_right he] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := walkTo_sound n _ h.2.2
      refine ⟨.step h1, fun q hq hlt => ?_⟩
      cases hq with
      | refl => exact h.2.1
      | step hq => exact h2 q hq hlt

/-- `NativeSlot`, given that the operands are admissible. -/
def nativeB : IrOpView → Bool
  | .alu64Imm _ d _ => wregOk d
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja .. | .exit
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | .fusedCmpBranch _ _ op .. => !fusedWritesDst op
  | op => decide (1 < op.maxCu) && (decide (op.maxCu ≤ op.slotSpan) && (fixedB op || (forkB op && op.slotSpan != 4)))

theorem nativeB_sound {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : nativeB op = true) :
    X64Native.NativeSlot op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have mac : ∀ {op : IrOpView}, (decide (1 < op.maxCu) && (decide (op.maxCu ≤ op.slotSpan) && (fixedB op || (forkB op && op.slotSpan != 4)))) = true →
      X64Native.NativeSlot op := fun h => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2, h3 | ⟨h3, h4⟩⟩ := h
    · exact .fixed (fixedB_sound h3) h1 h2
    · exact .fork (forkB_sound h3) h1 h2 h4
  have alu : ∀ {w32 isImm : Bool} {op : AluOp} {f : Fin 10} {src : Sbpf.Reg} {imm : Int32}, fusedOpOk w32 isImm op = true →
      (∀ r, aluSrc (aluView w32 isImm op f.val.toUInt8 src imm) = some r → r.toNat < 11) →
      X64Native.NativeSlot (aluView w32 isImm op f.val.toUInt8 src imm) := fun hok hs => by
    rcases aluView_cases hok _ _ _ with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r hs))
    · exact .op (.run (.div r hs))
  cases op with
  | alu64Imm op d imm =>
    obtain ⟨f, rfl⟩ := fin_reg h
    exact alu (w32 := false) (isImm := true) (src := 0) rfl (fun _ h => by cases h)
  | alu32Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact alu (w32 := true) (isImm := true) (src := 0) hw.2 (fun _ h => by cases h)
  | alu64Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    exact alu (w32 := false) (isImm := false) (imm := 0) hw.2 (fun _ h => by cases h; exact lt11 hw.1.2)
  | alu32Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    exact alu (w32 := true) (isImm := false) (imm := 0) hw.2 (fun _ h => by cases h; exact lt11 hw.1.2)
  | endian k d =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.run (.alu (.endian k f) (fun _ h => by cases h)))
  | lddw d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.alu (.lddw f imm) (fun _ h => by cases h)))
  | ldx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.ldx w f src off (lt11 hw.2)))
  | stx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.run (.stx w d src off (lt11 hw.1) (lt11 hw.2)))
  | stImm w d off imm => exact .op (.run (.stImm w d off imm (lt11 hw)))
  | fastFrameLoad w d off =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.far rfl (.ldx w f 10 off (by decide)))
  | fastFrameStoreReg w src off => exact .op (.far rfl (.stx w 10 src off (by decide) (lt11 hw)))
  | fastFrameStoreImm w off imm => exact .op (.far rfl (.stImm w 10 off imm (by decide)))
  | fastWinLoad ws w d base off delta =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.2
    exact .op (.far rfl (.ldx w f base off (lt11 hw.2)))
  | fastWinStoreReg ws w base src off delta =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.far rfl (.stx w base src off (lt11 hw.1.2) (lt11 hw.2)))
  | fastWinStoreImm ws w base off delta imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.far rfl (.stImm w base off imm (lt11 hw.2)))
  | ja off => exact .op (.ja off)
  | jcc64Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .op (.jcc (.imm64 c d off imm (lt11 hw.1)))
  | jcc32Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .op (.jcc (.imm32 c d off imm (lt11 hw.1)))
  | jcc64Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .op (.jcc (.reg64 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | jcc32Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .op (.jcc (.reg32 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | exit => exact .exit
  | fusedCmpBranch w32 isImm op cond d src off a c =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hw
    obtain ⟨f, rfl⟩ := fin_reg h1
    exact .test w32 isImm op cond f src off a c h3 (fun hi => lt11 (by rw [hi] at h2; exact h2)) (by simpa [nativeB] using h)
  | macroOp => exact mac h
  | _ => exact mac h

/-- What the slots of the walk from `pc` to `e` cost. -/
def costTo (ir : PackedIrProg) (e : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, pc => if pc < e then (ir.getSlot pc).maxCu + costTo ir e n (pc + (ir.getSlot pc).slotStride) else 0

theorem costTo_eq {ir : PackedIrProg} {e : Nat} : ∀ (n pc : Nat), e - pc < n → costTo ir e n pc = blockCuSum ir pc e
  | 0, _, h => by omega
  | n + 1, pc, h => by
    unfold costTo
    by_cases hlt : pc < e
    · have hp := (ir.getSlot pc).slotStride_pos
      rw [ite_eq_left hlt, blockCuSum_of_lt ir hlt, costTo_eq n _ (by omega)]
    · rw [ite_eq_right hlt, blockCuSum_of_ge ir (Nat.le_of_not_lt hlt)]

/-- The access of a lone slice behind guard `g`. -/
def loneOpB (g : WindowGuardPlan) : IrOpView → Bool
  | .fastWinLoad ws w d base off delta =>
    ws == 0 && delta == 0 && wregOk d && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && !g.writable
  | .fastWinStoreReg ws w base src off delta =>
    ws == 0 && delta == 0 && rregOk src && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | .fastWinStoreImm ws w base off delta _ =>
    ws == 0 && delta == 0 && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | _ => false

theorem loneOpB_sound {g : WindowGuardPlan} {op : IrOpView} (h : loneOpB g op = true) : ∃ out, LoneOp g op out := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | fastWinLoad ws w d base off delta =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨f, rfl⟩ := fin_reg h3
    exact ⟨_, .load w f base off (lt11 h4) ⟨h5, h6, h7, h8⟩⟩
  | fastWinStoreReg ws w base src off delta =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨_, .storeReg w base src off (lt11 h4) (lt11 h3) ⟨h5, h6, h7, h8⟩⟩
  | fastWinStoreImm ws w base off delta imm =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨_, .storeImm w base off imm (lt11 h4) ⟨h5, h6, h7, h8⟩⟩
  | _ => cases h

/-- An access through guard `g`: slot, base, offset, bytes and permission. -/
def throughB (g : WindowGuardPlan) (ws : UInt8) (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (delta : UInt16) (wr : Bool) : Bool :=
  g.winSlot == ws && g.baseReg == base && decide (g.minOff.toInt + (delta.toNat : Int) = off.toInt) &&
    decide (delta.toNat + w.bytes.toNat ≤ g.span.toNat) && (!wr || g.writable)

/-- A paired access through one of the guards `gs`. -/
def pairB (ir : PackedIrProg) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .macroOp .winLoadPair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 _ base off _ => decide (a0.toNat < 2 ^ 16) && ((gs.any fun g => g.winSlot == ws && (g.baseReg == base &&
        (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat)))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | .macroOp .winStorePair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base _ off _ => (decide (a0.toNat < 2 ^ 16) && decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8)) &&
        ((gs.any fun g => g.winSlot == ws && (g.baseReg == base && (g.writable &&
          (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat))))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | _ => false

theorem pairB_sound {ir : PackedIrProg} {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {ver : Version} {n pc : Nat}
    {op : IrOpView} (wf : PackedIrWf ir) (hw : op.operandOk ver n pc = true) (h : pairB ir gs pc op = true) : GuardedOp ir fast F xmm gs pc op := by
  unfold pairB at h
  split at h
  · split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨hd, ⟨g, hg, rfl, rfl, ho, hs⟩, hn⟩ := h
      simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true] at hw
      obtain ⟨d1, rfl⟩ := fin_reg hw.1.1.1.1.2
      obtain ⟨d2, rfl⟩ := fin_reg hw.1.1.1.2
      exact .pair (X64ColdMacro.windowlessB_sound wf hn) g hg d1 d2 _ _ _ _ _ _ _ hin ho hs hd
    · cases h
  · split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hd, hlow⟩, ⟨g, hg, rfl, rfl, hwr, ho, hs⟩, hn⟩ := h
      simp only [IrOpView.operandOk, macroOperandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact .storePair (X64ColdMacro.windowlessB_sound wf hn) g hg _ _ hw.1.1.1.1.2 hw.1.1.1.2 _ _ _ _ _ _ _ hin ho hs hd hlow hwr
    · cases h
  · cases h

/-- An operation of a slice behind the guards `gs`, given that its operands are admissible. -/
def guardOpB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d && !trapsOnDiv op
  | .alu64Reg op _ _ | .alu32Imm op _ _ | .alu32Reg op _ _ => !trapsOnDiv op
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. => true
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | .fastWinLoad ws w d base off delta => wregOk d && gs.any fun g => throughB g ws w base off delta false
  | .fastWinStoreReg ws w base src off delta => rregOk src && gs.any fun g => throughB g ws w base off delta true
  | .fastWinStoreImm ws w base off delta _ => gs.any fun g => throughB g ws w base off delta true
  | op => fixedB op || (forkB op || pairB ir gs pc op)

theorem throughB_sound {gs : List WindowGuardPlan} {ws : UInt8} {w : MemWidth} {base : Sbpf.Reg} {off : Int16} {delta : UInt16}
    {wr : Bool} (h : (gs.any fun g => throughB g ws w base off delta wr) = true) : ∃ g ∈ gs, g.winSlot = ws ∧ g.baseReg = base ∧
      g.minOff.toInt + (delta.toNat : Int) = off.toInt ∧ delta.toNat + w.bytes.toNat ≤ g.span.toNat ∧ (wr = true → g.writable = true) := by
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
  simp only [throughB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨g, hg, h1, h2, h3, h4, fun hw => h5.resolve_left (by rw [hw]; decide)⟩

theorem guardOpB_sound {ir : PackedIrProg} (wf : PackedIrWf ir) {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {ver : Version} {n pc : Nat}
    {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : guardOpB ir fast F xmm gs pc op = true) : GuardedOp ir fast F xmm gs pc op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have nt : ∀ {a : AluOp}, trapsOnDiv a = false → NoTrap a := fun {a} h => by cases a <;> first | trivial | cases h
  cases op with
  | alu64Imm op d imm =>
    simp only [guardOpB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h)
    · exact absurd (nt h.2) hn
  | alu32Imm op d imm =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h)
    · exact absurd (nt h) hn
  | alu64Reg op d src =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := false) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h; exact lt11 hw.1.2)
    · exact absurd (nt h) hn
  | alu32Reg op d src =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := true) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h; exact lt11 hw.1.2)
    · exact absurd (nt h) hn
  | endian k d =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .alu (.endian k f) (fun _ h => by cases h)
  | lddw d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .alu (.lddw f imm) (fun _ h => by cases h)
  | nop c => exact .nop c
  | checkedWindow ws wr base mo span =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have h2 : ws.toNat < 2 := by simpa [winSlotOk] using hw.1
    refine .window ws wr base mo span ?_
    rcases (by omega : ws.toNat = 0 ∨ ws.toNat = 1) with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  | fastFrameLoad w d off =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .frameLoad w f off h.1.1 h.1.2 (frameHome_of h.2 _ off).1
  | fastFrameStoreReg w src off =>
    simp only [guardOpB, Bool.and_eq_true] at h
    exact .frameStoreReg w src off (lt11 hw) h.1.1 h.1.2 (frameHome_of h.2 _ off).2
  | fastFrameStoreImm w off imm =>
    simp only [guardOpB, Bool.and_eq_true] at h
    exact .frameStoreImm w off imm h.1 h.2
  | fastWinLoad ws w d base off delta =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    obtain ⟨g, hg, rfl, rfl, h3, h4, -⟩ := throughB_sound h.2
    exact .load g hg w f off delta h3 h4
  | fastWinStoreReg ws w base src off delta =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨g, hg, rfl, rfl, h3, h4, h5⟩ := throughB_sound h.2
    exact .storeReg g hg w src (lt11 h.1) off delta h3 h4 (h5 rfl)
  | fastWinStoreImm ws w base off delta imm =>
    obtain ⟨g, hg, rfl, rfl, h3, h4, h5⟩ := throughB_sound (show (gs.any _) = true from h)
    exact .storeImm g hg w off delta imm h3 h4 (h5 rfl)
  | macroOp => exact (Bool.or_eq_true _ _ |>.mp h).elim (fun h => .fusedOp (fixedB_sound h)) fun h =>
      (Bool.or_eq_true _ _ |>.mp h).elim (fun h => .fork (forkB_sound h)) (pairB_sound wf hw)
  | _ => cases h

/-! ## Certificates -/

/-- `Passes`. -/
def passesB (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (cs cs' : List Cert) : Bool :=
  cs'.all fun c => (cs.contains c && (c.keptBy op && (madeAt xmm pc op).all fun d => c.reg != d.reg)) || madeAt xmm pc op == some c

theorem passesB_sound {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} {cs cs' : List Cert} (h : passesB xmm pc op cs cs' = true) :
    Passes xmm pc op cs cs' := fun c hc => by
  have := List.all_eq_true.mp h c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Option.all_eq_true, bne_iff_ne, ne_eq] at this
  exact this.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) id

/-- A slot that falls through as it branches. -/
def branchyB : IrOpView → Bool
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. => true
  | _ => false

theorem branchyB_sound {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : branchyB op = true) : Branchy op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | jcc64Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.imm64 c d off imm (lt11 hw.1))
  | jcc32Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.imm32 c d off imm (lt11 hw.1))
  | jcc64Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.reg64 c d src off (lt11 hw.1.1) (lt11 hw.1.2))
  | jcc32Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.reg32 c d src off (lt11 hw.1.1) (lt11 hw.1.2))
  | fusedCmpBranch w32 isImm op cond d src off a c =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1.1.1
    exact .fused w32 isImm op cond f src off a c
  | _ => cases h

/-- `SlotCert`, over the table `K`. -/
def slotCertB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (K.getD (pc + op.slotStride) []).isEmpty ||
    ((guardOpB ir fast F xmm [] pc op || branchyB op) && passesB xmm pc op (K.getD pc []) (K.getD (pc + op.slotStride) []))

/-- `MirrorOp`. -/
def mirrorB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (cs : List Cert) (pc : Nat) : IrOpView → Bool
  | .fastFrameStoreReg .b8 r off => fast && (frameFits F .b8 off && (wregOk r && (decide (7 ≤ (X64Xmm.hint xmm pc).frame.toNat) &&
      decide ((X64Xmm.hint xmm pc).frame.toNat < 16))))
  | .fastFrameLoad .b8 d off => fast && (frameFits F .b8 off && (wregOk d && ((X64Xmm.hint xmm pc).frame != 0 &&
      cs.contains (.slot (X64Xmm.hint xmm pc).frame off))))
  | _ => false

theorem mirrorB_sound {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {cs : List Cert} {pc : Nat} {op : IrOpView}
    (h : mirrorB fast F xmm cs pc op = true) : MirrorOp fast F xmm cs pc op := by
  unfold mirrorB at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨f, rfl⟩ := fin_reg h3
    exact .store f _ h1 h2 h4
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨f, rfl⟩ := fin_reg h3
    exact .load f _ h1 h2 h4 h5
  · cases h

/-- An ordinary slot of a covered block, or a frame access with a vector register (`Simple`). -/
def simpleB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (slotB fast F xmm pc op && slotCertB ir fast F xmm K pc op) ||
    (mirrorB fast F xmm (K.getD pc []) pc op && passesB xmm pc op (K.getD pc []) (K.getD (pc + 1) []))

theorem slotQ_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {q : Nat} (hp : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots)
    (h : (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q (ir.getSlot q) &&
      slotCertB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certTable ir plan) q (ir.getSlot q)) = true) :
    SlotQ ir plan fast q (ir.getSlot q) := by
  rw [Bool.and_eq_true] at h
  refine ⟨slotB_sound (wf q hq) h.1, ?_⟩
  have h2 := h.2
  unfold slotCertB at h2
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at h2
  exact h2.imp id fun ⟨h3, h4⟩ => ⟨h3.imp (guardOpB_sound hp (wf q hq)) (branchyB_sound (wf q hq)), passesB_sound h4⟩

theorem simpleB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {q : Nat} (hp : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots)
    (h : simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certTable ir plan) q (ir.getSlot q) = true) :
    Simple ir plan fast (SlotQ ir plan fast) q := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .inl (slotQ_sound hp wf hq h)
  · rw [Bool.and_eq_true] at h
    exact .inr ⟨mirrorB_sound h.1, passesB_sound h.2⟩

/-! ## Guarded slices -/

/-- `Serves`. -/
def servesB (cs : List Cert) (u : X64Xmm.Use) (g : WindowGuardPlan) : Bool :=
  u.nullable && cs.any fun c => match c with
    | .win x base mo span wr => x == u.xmm && (base == g.baseReg && ((!g.writable || wr) && (decide (mo.toInt ≤ g.minOff.toInt) &&
        (decide (u.delta.toInt = g.minOff.toInt - mo.toInt) && decide ((g.minOff.toInt - mo.toInt).toNat + g.span.toNat ≤ span.toNat)))))
    | .slot .. => false

theorem servesB_sound {cs : List Cert} {u : X64Xmm.Use} {g : WindowGuardPlan} (h : servesB cs u g = true) : Serves cs u g := by
  unfold servesB at h
  rw [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨h1, c, hc, h2⟩ := h
  cases c with
  | slot => cases h2
  | win x base mo span wr =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    obtain ⟨rfl, rfl, h3, h4, h5, h6⟩ := h2
    exact ⟨h1, mo, span, wr, hc, fun hw => h3.resolve_left (by rw [hw]; decide), (g.minOff.toInt - mo.toInt).toNat, by omega, by omega, h6⟩

/-- A copy of a pointer goes to a register of its own, and one of the guards has the window. -/
def saveB (x : UInt8) (ws : UInt8) (gs : List WindowGuardPlan) : Bool :=
  x == 0 || (decide (7 ≤ x.toNat) && (decide (x.toNat < 16) && gs.any fun g => g.winSlot == ws))

theorem saveB_sound {x ws : UInt8} {gs : List WindowGuardPlan} (h : saveB x ws gs = true) :
    x = 0 ∨ (7 ≤ x.toNat ∧ x.toNat < 16) ∧ ∃ g ∈ gs, g.winSlot = ws := by
  unfold saveB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩

/-- `innerCerts`, over the table `K`. -/
def innerB (K : Array (List Cert)) (h : X64Xmm.Hint) (s : Nat) (gs : List WindowGuardPlan) (q : Nat) : List Cert :=
  if q = s then behindGuards h gs (K.getD q []) else K.getD q []

/-- What the walk over a guarded slice `[s, stop)` checks at one slot: the operation, that only the last one writes a window's base,
    that the emitter's scan saw its scratch registers, and what it does to the certificates. -/
def guardSlotB (ir : PackedIrProg) (fast : Bool) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (h : X64Xmm.Hint) (gs : List WindowGuardPlan)
    (s e pc : Nat) (op : IrOpView) : Bool :=
  (guardOpB ir fast ir.cfg.stackFrameSize xmm gs pc op || mirrorB fast ir.cfg.stackFrameSize xmm (innerB K h s gs pc) pc op) &&
    ((decide (e ≤ pc + op.slotStride) || gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) &&
    (((!(opClobbersWinRegs op).1 || (sliceClobbersWinRegs ir s e).1) && (!(opClobbersWinRegs op).2 || (sliceClobbersWinRegs ir s e).2)) &&
      passesB xmm pc op (innerB K h s gs pc) (innerB K h s gs (pc + op.slotStride))))

/-- The replay of the slots `[s, e)`: on the shared stepper if it takes them, else as an unguarded copy. -/
def replayB (ir : PackedIrProg) (s e : Nat) : Bool :=
  if coldTakes ir s e 0 then wholeAll ir e (e - s) s
  else walkAll ir (fun q op => match op with | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => X64ColdMacro.pairAtB ir q | _ => true) e (e - s + 1) s

theorem replayB_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) {s e : Nat} (hn : e ≤ ir.numSlots) (h : replayB ir s e = true) :
    (coldTakes ir s e 0 = true ∧ ∀ q, s ≤ q → q < e → X64ColdMacro.MacroIn ir e q) ∨
      (coldTakes ir s e 0 = false ∧ ∀ q, Strides ir s q → q < e → Pairless (ir.getSlot q) ∨ ∃ i t, X64ColdMacro.PairAt ir q i t) := by
  unfold replayB at h
  split at h
  · rename_i ht
    exact .inl ⟨ht, fun q h1 h2 => wholeAll_sound hw wf hn _ _ h q h1 (by omega) h2⟩
  · rename_i ht
    refine .inr ⟨by simpa using ht, fun q hq hlt => ?_⟩
    have := walkAll_sound _ _ h q hq hlt
    revert this
    generalize ir.getSlot q = op
    intro this
    split at this
    · exact .inr (X64ColdMacro.pairAtB_sound this)
    · exact .inr (X64ColdMacro.pairAtB_sound this)
    · rename_i h1 h2
      left
      unfold Pairless
      split
      · exact h1 _ _ _ _ _ _ _ _ _ rfl
      · exact h2 _ _ _ _ _ _ _ _ _ rfl
      · trivial

/-- Block `i` takes window checks from the block in front of it. -/
def takesB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := i != 0 && routedAt ir (drvInp plan) (i - 1)

/-- Slice `sl` opens block `i`. -/
def opensB (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool := sl.startPc == ((drvInp plan).block i).startPc

theorem body_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} :
    slBody ir plan i sl = none ↔ (opensB plan i sl && takesB ir plan i) = false := by
  unfold slBody opensB takesB
  cases sl.startPc == ((drvInp plan).block i).startPc with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases i with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      show (routeAt ir (drvInp plan) k _).map Prod.fst = none ↔ _
      unfold routeAt
      cases h : routedAt ir (drvInp plan) k <;> simp [h]

theorem route_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} :
    slRoute ir plan i sl = none ↔ (opensB plan i sl && routedAt ir (drvInp plan) i) = false := by
  unfold slRoute opensB routeAt
  cases sl.startPc == ((drvInp plan).block i).startPc <;> cases routedAt ir (drvInp plan) i <;> simp

/-- Guard `f` covers what guard `g` asks for, from the same address. -/
def coversB (f g : WindowGuardPlan) : Bool :=
  f.winSlot == g.winSlot && (f.baseReg == g.baseReg && (f.minOff == g.minOff && (f.writable == g.writable &&
    decide (g.span.toNat ≤ f.span.toNat))))

/-- Slice `sl` of block `i` may hand the windows of `gs` to block `i + 1`. -/
def edgeB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) (gs : List WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let b := (drvInp plan).block i
  let c := (drvInp plan).block (i + 1)
  let k := kindAt ir (drvInp plan) (i + 1)
  WindowEdges.isConditional (ir.getSlot e) && (e + 1 == b.endPc.toNat &&
    (sl.cuConsumedBefore.toNat + costTo ir e (e - s + 1) s + 1 == b.blockMaxCu.toNat &&
    (walkAll ir (fun _ op => gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) e (e - s + 1) s &&
    (c.startPc.toNat == b.endPc.toNat && (!c.slices.isEmpty && (!(guardsOf k).isEmpty &&
    (guardsOf k).all fun g => gs.any (fun f => coversB f g) && !spills ir c.slices[0]! g))))))

theorem edgeB_sound {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} {gs : List WindowGuardPlan} (wf : OperandWf ir)
    (hn : sl.endPc.toNat < ir.numSlots) (h : edgeB ir plan i sl gs = true) : EdgeOk ir plan i sl gs := by
  simp only [edgeB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [costTo_eq _ _ (Nat.lt_succ_self _)] at h3
  refine ⟨?_, h2, h3, fun g hg q hq hlt => ?_, h5, h6, fun hk => (by rw [hk] at h7; cases h7), fun g hg => ?_, fun g hg => (h8 g hg).2⟩
  · have hw := wf _ hn
    have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
    revert h1 hw
    cases ir.getSlot sl.endPc.toNat <;> intro h1 hw <;> first
      | (cases h1; done)
      | (simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
         first
           | exact ⟨_, .imm64 _ _ _ _ (lt11 hw.1)⟩
           | exact ⟨_, .imm32 _ _ _ _ (lt11 hw.1)⟩
           | exact ⟨_, .reg64 _ _ _ _ (lt11 hw.1.1) (lt11 hw.1.2)⟩
           | exact ⟨_, .reg32 _ _ _ _ (lt11 hw.1.1) (lt11 hw.1.2)⟩)
  · have := walkAll_sound _ _ h4 q hq hlt
    simp only [List.all_eq_true, beq_iff_eq] at this
    exact this g hg
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp (h8 g hg).1
    simp only [coversB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨f, hf, h⟩

/-- `headOnly`. -/
def headB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool :=
  !(opensB plan i sl && routedAt ir (drvInp plan) i) && (!(opensB plan i sl && takesB ir plan i) &&
    ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty && loneHead ir sl.startPc.toNat sl.endPc.toNat))

theorem headB_eq (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) : headB ir plan i sl = headOnly ir plan i sl := by
  have h1 : (slRoute ir plan i sl).isNone = !(opensB plan i sl && routedAt ir (drvInp plan) i) := by
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, route_none, Bool.not_eq_true']
  have h2 : (slBody ir plan i sl).isNone = !(opensB plan i sl && takesB ir plan i) := by
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, body_none, Bool.not_eq_true']
  unfold headB headOnly
  rw [h1, h2, Bool.and_assoc, Bool.and_assoc]

/-- `guardStop`. -/
def stopB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (g1 : Option WindowGuardPlan) (sl : MachSlice) : Nat :=
  if g1.isNone && headB ir plan i sl then sl.startPc.toNat + 1 else sl.endPc.toNat

theorem stopB_eq (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (g1 : Option WindowGuardPlan) (sl : MachSlice) :
    stopB ir plan i g1 sl = guardStop ir plan i g1 sl := by
  unfold stopB guardStop; rw [headB_eq]

/-- A guarded slice of block `i` behind the guards `g0` and `g1`. -/
def guardB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let e := stopB ir plan i g1 sl
  let gs := guardPair g0 g1
  let hands := opensB plan i sl && routedAt ir (drvInp plan) i
  let takes := opensB plan i sl && takesB ir plan i
  g1.all (fun g => g0.winSlot != g.winSlot) && ((h.first.xmm == 0 || servesB (K.getD s []) h.first g0) &&
    (g1.all (fun g => h.second.xmm == 0 || servesB (K.getD s []) h.second g) && (saveB h.save0 0 gs && (saveB h.save1 1 gs &&
    ((h.save0 == 0 || h.save0 != h.save1) && ((!(g1.isNone && headB ir plan i sl) || (ir.getSlot s).maxCu == 1) &&
    ((hands || (takes || !(g1.isNone && (h.first.xmm == 0 && (e == s + 1 && X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g0))))) &&
    (gs.all (fun g => (g.winSlot == 0 || g.winSlot == 1) && rregOk g.baseReg && decide (0 < g.span.toNat) && decide (g.span.toNat < 2 ^ 31)) &&
    (decide (s < e) && (decide (e ≤ sl.endPc.toNat) &&
    (walkTo ir (guardSlotB ir fast (drvXmm ir (drvInp plan)) K h gs s e) e (e - s + 1) s &&
    ((K.getD e []).all (fun c => mended h c && (decide (7 ≤ c.reg.toNat) && decide (c.reg.toNat < 16))) &&
    (h.repair.all (fun f => fast && (decide (f.xmm.toNat < 16) && frameFits ir.cfg.stackFrameSize .b8 f.off)) &&
    (linearDeoptEnd ir s e == e && (replayB ir s e &&
    ((!hands || (decide (sl.endPc.toNat < ir.numSlots) && edgeB ir plan i sl gs)) &&
    (!takes || (innerB K h s gs s).isEmpty)))))))))))))))))

theorem guardB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} {sl : MachSlice} {g0 : WindowGuardPlan}
    {g1 : Option WindowGuardPlan} (hw : PackedIrWf ir) (wf : OperandWf ir) (hn : sl.endPc.toNat ≤ ir.numSlots)
    (hk : slKind ir plan i sl = match g1 with
      | none => .guarded1 g0
      | some g => .guarded2 g0 g) (h : guardB ir plan (certTable ir plan) fast i sl g0 g1 = true) : GuardOk ir plan i fast sl g0 g1 := by
  unfold guardB at h
  dsimp only at h
  rw [stopB_eq, headB_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, Option.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19⟩ := h
  obtain ⟨w1, w2⟩ := walkTo_sound _ _ h12
  have at_ : ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl → _ := fun q hq hlt => by
    have := w2 q hq hlt
    simp only [guardSlotB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  exact
    { edge := fun hr => by
        rcases h18 with h18 | h18
        · exact absurd (route_none.mpr h18) hr
        · exact edgeB_sound wf h18.1 h18.2
      bare := fun hb => by
        rcases h19 with h19 | h19
        · exact absurd (body_none.mpr h19) hb
        · exact List.isEmpty_iff.mp h19
      kind := by cases g1 <;> exact hk
      differ := h1, first := h2.imp id servesB_sound
      second := fun g hg => (h3 g hg).imp id servesB_sound, save0 := saveB_sound h4, save1 := saveB_sound h5, apart := h6
      head := fun hg hs => h7.resolve_left (by rw [hg]; simp only [Option.isNone_none, Bool.true_and]; rw [hs]; decide)
      notFit := fun hg hb hr hx hs => by
        have h8 := (h8.resolve_left (by rw [← Bool.and_eq_true, route_none.mp hr]; decide)).resolve_left
          (by rw [← Bool.and_eq_true, body_none.mp hb]; decide)
        subst hg
        simp only [Option.isNone_none, Bool.true_and, hx, beq_self_eq_true, hs] at h8
        exact h8
      slot := fun g hg => (h9 g hg).1.1.1
      base := fun g hg => by have := (h9 g hg).1.1.2; simpa [rregOk] using this
      span := fun g hg => ⟨(h9 g hg).1.2, (h9 g hg).2⟩
      lt := h10, le := h11, lands := w1
      ops := fun q hq hlt => (at_ q hq hlt).1.imp (guardOpB_sound hw (wf q (by omega))) mirrorB_sound
      bases := fun g hg q hq hlt => ((at_ q hq (by omega)).2.1.resolve_left (by omega)) g hg
      scan := fun q hq hlt => ⟨fun hc => (at_ q hq hlt).2.2.1.1.resolve_left (by rw [hc]; decide),
        fun hc => (at_ q hq hlt).2.2.1.2.resolve_left (by rw [hc]; decide)⟩
      passes := fun q hq hlt => passesB_sound (at_ q hq hlt).2.2.2
      mend := fun c hc => h13 c hc
      repair := fun f hf => h14 f hf
      linear := h15, replay := replayB_sound hw wf (by omega) h16 }

/-- One slice of a covered block. -/
def sliceB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let P := simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) K
  match slKind ir plan i sl with
  | .plain => walkAll ir P e (e - s + 1) s
  | .guarded1 g => (!(opensB plan i sl && (takesB ir plan i || routedAt ir (drvInp plan) i)) && (h.first.xmm == 0 && (decide (h.save0.toNat < 16) && (h.save1 == 0 &&
      (((h.repair.isEmpty && loneHead ir s e) || s + 1 == e) &&
        (X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g && (loneOpB g (ir.getSlot s) &&
          ((K.getD (s + 1) []).all (fun c => !g.writable && (c.keptBy (ir.getSlot s) && ((behindGuards h [g] (K.getD s [])).contains c &&
            decide (7 ≤ c.reg.toNat)))) && walkAll ir P e (e - s + 1) (s + 1))))))))) ||
      (guardB ir plan K fast i sl g none && walkAll ir P e (e - stopB ir plan i none sl + 1) (stopB ir plan i none sl))
  | .guarded2 g g' => guardB ir plan K fast i sl g (some g')

/-- The slices `l` follow one another from slot `pc` with `cu` units used to the end of the block. -/
def slicesB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : List MachSlice → Nat → Nat → Bool
  | [], pc, cu => pc == ((drvInp plan).block i).endPc.toNat && cu == ((drvInp plan).block i).blockMaxCu.toNat
  | sl :: l, pc, cu =>
    let s := sl.startPc.toNat
    let e := sl.endPc.toNat
    pc == s && (cu == sl.cuConsumedBefore.toNat && (decide (s < e) && (decide (e ≤ ((drvInp plan).block i).endPc.toNat) &&
      (walkTo ir (fun _ _ => true) e (e - s + 1) s && (sliceB ir plan K fast i sl &&
        slicesB ir plan K fast i l e (cu + costTo ir e (e - s + 1) s))))))

theorem slicesB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} (hw : PackedIrWf ir) (wf : OperandWf ir)
    (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots) :
    ∀ (l : List MachSlice) (pc cu : Nat), slicesB ir plan (certTable ir plan) fast i l pc cu = true →
      SlicesOk ir plan i fast (SlotQ ir plan fast) l pc cu
  | [], pc, cu, h => by
    simp only [slicesB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]; exact .nil
  | sl :: l, pc, cu, h => by
    simp only [slicesB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, h3, h4, h5, h6, h7⟩ := h
    rw [costTo_eq _ _ (Nat.lt_succ_self _)] at h7
    have ih := slicesB_sound hw wf hn l _ _ h7
    refine .cons sl l ?_ h3 h4 (walkTo_sound _ _ h5).1 ih
    have slots : ∀ {n q0 : Nat}, walkAll ir (simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certTable ir plan)) sl.endPc.toNat n q0 = true →
        ∀ q, Strides ir q0 q → q < sl.endPc.toNat → Simple ir plan fast (SlotQ ir plan fast) q :=
      fun h q hq hlt => simpleB_sound hw wf (by omega) (walkAll_sound _ _ h q hq hlt)
    unfold sliceB at h6
    dsimp only at h6
    cases hk : slKind ir plan i sl with
    | plain => rw [hk] at h6; exact .plain hk (slots h6)
    | guarded1 g =>
      rw [hk] at h6
      rcases Bool.or_eq_true _ _ |>.mp h6 with h6 | h6
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h6
        obtain ⟨g0, g1, g2, g3, g4, g5, g6, gc, g7⟩ := h6
        refine .lone g ⟨body_none.mpr (by cases ho : opensB plan i sl <;> simp_all), route_none.mpr (by cases ho : opensB plan i sl <;> simp_all),
          hk, g1, g2, g3, g4, g5, loneOpB_sound g6, fun c hc => ?_⟩ (slots g7)
        have := List.all_eq_true.mp gc c hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at this
        exact this
      · rw [Bool.and_eq_true, stopB_eq] at h6
        exact .guarded g none (guardB_sound hw wf (by omega) hk h6.1) (slots h6.2)
    | guarded2 g g' =>
      rw [hk] at h6
      have G := guardB_sound (g1 := some g') hw wf (by omega) hk h6
      exact .guarded g (some g') G fun q hq hlt => by
        have := hq.le
        have e : guardStop ir plan i (some g') sl = sl.endPc.toNat := rfl
        omega

/-- A slot the emitter and the planner walk alike; an unchecked frame load needs fixed frames. -/
def opB (fast : Bool) (op : IrOpView) : Bool :=
  op.slotStride == op.slotSpan && (fast || match op with | .fastFrameLoad .. => false | _ => true)

/-- `EntryCert`: `mask` names the registers the block clears. -/
def entryB (mask : UInt16) (cs : List Cert) : Bool :=
  cs.all fun c => match c with
    | .win x .. => decide (7 ≤ x.toNat) && (decide (x.toNat < 16) && X64ColdRepair.cleared mask [7, 8, 9, 10, 11, 12] (X64XmmProofs.xreg x))
    | .slot .. => false

/-- `SpinOk`: a block the emitter may unroll. -/
def spinB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  (match kindAt ir (drvInp plan) i with | .plain => true | _ => false) && (!takesB ir plan i && (!routedAt ir (drvInp plan) i &&
    ((K.getD s []).isEmpty && ((K.getD e []).isEmpty &&
      walkAll ir (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) e (e - s + 1) s))))

theorem hot_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (h : takesB ir plan i = false) : (hot ir (drvInp plan) i).2 = none := by
  unfold takesB at h
  cases i with
  | zero => rfl
  | succ k =>
    show (routeAt ir (drvInp plan) k _).map Prod.fst = none
    have h : routedAt ir (drvInp plan) k = false := by simpa using h
    unfold routeAt; rw [h]; rfl

theorem spinB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} (wf : OperandWf ir) (hn : plan.blocks[i]!.endPc.toNat ≤ ir.numSlots)
    (h : spinB ir plan (certTable ir plan) fast i = true) : SpinOk ir plan fast i := by
  simp only [spinB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, hot_none h2, h3, fun q hq hlt => slotB_sound (wf q (by omega)) (walkAll_sound _ _ h6 q hq hlt), h4, h5⟩
  revert h1
  cases kindAt ir (drvInp plan) i <;> first | exact fun _ => rfl | exact fun h => nomatch h

/-- One block of a covered program. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  ((loopOf ir plan i).isNone || spinB ir plan K fast i) &&
  (if ((drvInp plan).block i).slices.isEmpty then
      walkAll ir (fun q op => slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q op &&
        slotCertB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) K q op) e (e - s + 1) s
    else slicesB ir plan K fast i ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) &&
  entryB (clearAt ir (drvInp plan) i) (K.getD s []) &&
  walkAll ir (fun _ => opB fast) e (e - s + 1) s &&
  (decide (c ≤ 1) || isPureFixedSlotOocBlock ir s e || (coldAll ir (e - s) s && coldTakes ir s e c) ||
    (!coldTakes ir s e c && walkTo ir (fun q op => nativeB op || X64ColdMacro.pairAtB ir q) e (e - s + 1) s))

/-! ## Indirect calls -/

/-- The planner's call target of slot `pc`, and what the slot asks of the text (`MidOk`). -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (tg : Array Nat) (pc : Nat) : Bool :=
  let inp := drvInp plan
  let t := tg[pc]!
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => backB ir K (pc + 1)
    | _ => true) &&
  if ir.isLeader pc then
    decide (1 ≤ t) && (decide (t - 1 < inp.headers.size) && (decide (t < X64Stream.midBase) &&
      ((inp.block (t - 1)).startPc.toNat == pc && inp.headers[t - 1]!.startPc.toNat == pc)))
  else if ir.getSlot pc == .empty then t == 0
  else t == X64Stream.midBase + pc && match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => wordB ir plan K pc i
    | .error _ => true

/-- `MidOk`, for a program with indirect calls the planner's walk met. -/
def midB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) : Bool :=
  !(plan.hasCallReg && (Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir)).isNone) || (decide (ir.numSlots < 2 ^ 30) && ((drvInp plan).targets.size == ir.numSlots &&
    (List.range ir.numSlots).all (midSlotB ir plan K (drvInp plan).targets)))

theorem midB_sound {ir : PackedIrProg} {plan : MachPlan} (h : midB ir plan (certTable ir plan) = true) (hcr : CallxLive ir plan) : MidOk ir plan := by
  simp only [midB, hcr.1, hcr.2, Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ pc, pc < ir.numSlots → _ := fun pc hpc => Bool.and_eq_true_iff.mp (h3 pc hpc)
  refine ⟨⟨h2, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_, fun pc hpc hl => ?_⟩, h1, fun pc hpc hc => ?_, fun pc hpc hl he i hi => ?_⟩
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at k
    exact k.1
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at k
    exact k
  · have k := (key pc hpc).2
    simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    exact ⟨_, k2, by omega, by omega, k4, k5⟩
  · have k := (key pc hpc).1
    rcases hc with ⟨t, hc⟩ | ⟨r, hc⟩ <;> (rw [hc] at k; exact k)
  · have k := (key pc hpc).2
    simp only [hl, he, hi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at k
    exact k.2

/-- **The check.** -/
def coverB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Bool :=
  let K := certTable ir plan
  !(ir.getSlot ir.entryPc == .empty) && (clearAt ir (drvInp plan) 0 == 0 &&
    ((List.range plan.blocks.size).all (blockB ir plan K fast) && midB ir plan K))

/-- **A program that passes the check is covered**, underfunded entries included. -/
theorem covered_of_check {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} (wf : TargetIrWf ir)
    (canon : CanonicalPlanWf packedSemantics ir plan) (fits : DriverFits ir plan)
    (fixed : fast = true → Trjitt.Ir.FrameSafe ir) (h : coverB ir plan fast = true) :
    Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i := by
  simp only [coverB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have key : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i ∧ ColdOk ir plan i := by
    intro i hi
    have hb := h.2.2.1 i hi
    simp only [blockB, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h2, h3⟩, hc⟩, h4⟩, h5⟩ := hb
    have hv := canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
    rw [← getElem!_pos _ i hi] at hv
    have eE : plan.blocks[i]!.endPc = ((drvInp plan).block i).endPc := by rw [ofPlan_block plan i hi]; rfl
    refine ⟨⟨(Bool.or_eq_true _ _ |>.mp h2).imp Option.isNone_iff_eq_none.mp (spinB_sound wf.operands hv.2.1), ?_, fun c hx => ?_, fun q hq hlt => ?_⟩, ?_⟩
    · split at h3
      · rename_i hs
        exact .inl ⟨hs, fun q hq hlt => slotQ_sound wf.toPackedIrWf wf.operands (by omega) (walkAll_sound _ _ h3 q hq hlt)⟩
      · rename_i hs
        exact .inr ⟨Bool.eq_false_iff.mpr hs, slicesB_sound wf.toPackedIrWf wf.operands (by rw [← eE]; exact hv.2.1) _ _ _ h3⟩
    · have eS : plan.blocks[i]!.startPc = ((drvInp plan).block i).startPc := by rw [ofPlan_block plan i hi]; rfl
      rw [← eS] at hx
      have := List.all_eq_true.mp hc c hx
      cases c with
      | slot => cases this
      | win x base mo span wr =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨x, base, mo, span, wr, rfl, ⟨this.1, this.2.1⟩, this.2.2⟩
    · have ho := walkAll_sound _ _ h4 q hq hlt
      simp only [opB, Bool.and_eq_true, beq_iff_eq] at ho
      refine ⟨ho.1, fun hf w dst off he => ?_⟩
      rw [hf, he] at ho; simp at ho
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h5
      rcases h5 with ((h5 | h5) | ⟨h5, h6⟩) | ⟨h5, h6⟩
      · exact .inl (.inl h5)
      · exact .inl (.inr h5)
      · exact .inr (.inl ⟨fun pc a b => coldAll_sound wf.toPackedIrWf wf.operands hv.2.1 _ _ h5 pc a ⟨by omega, b⟩, h6⟩)
      · obtain ⟨w1, w2⟩ := walkTo_sound _ _ h6
        exact .inr (.inr ⟨by simpa using h5, w1, fun q hq hlt =>
          (Bool.or_eq_true _ _ ▸ w2 q hq hlt : _ ∨ _).imp (nativeB_sound (wf.operands q (by omega))) X64ColdMacro.pairAtB_sound⟩)
  exact ⟨⟨wf, canon, h.1, fits, h.2.1, fixed, fun i hi => (key i hi).1, midB_sound h.2.2.2⟩, fun i hi => (key i hi).2⟩

#trjitt_verify_axioms midB_sound
#trjitt_verify_axioms edgeB_sound
#trjitt_verify_axioms guardB_sound
#trjitt_verify_axioms slicesB_sound
#trjitt_verify_axioms slotB_sound
#trjitt_verify_axioms spinB_sound
#trjitt_verify_axioms nativeB_sound
#trjitt_verify_axioms covered_of_check

end Trjitt.Backend.X64CoverCheck
