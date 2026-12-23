import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64ColdBroke
import Trjitt.Backend.X64WindowGuard
import Trjitt.Backend.X64PubkeyCold

/-!
# The simulation knows an operation the tests of `X64Cover` accept

`slotB_sound`, `guardOpB_sound` and `nativeB_sound`: such an operation has the shape the simulation of ordinary slots, of slots behind window checks, and of unguarded copies takes.
-/

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.FrameGuest Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.ColdOp
open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit Trjitt.Backend.X64ReturnSites

/-! ## Slots -/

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
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨s, rfl⟩ := fin_reg h2
    exact .rot _ _ _ d s _ _ _ _ h3
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1; obtain ⟨s, rfl⟩ := fin_reg h2; obtain ⟨i, rfl⟩ := fin_reg h3
    exact .shiftAdd _ _ _ d s i _ _ _ h4 h5

theorem quotB_sound {op : IrOpView} (h : quotB op = true) : X64QuotSlot.QuotSlot op := by
  unfold quotB at h
  split at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.false_eq_true] at h
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1
    exact .q64 _ _ _ d _ _ _ _ _ h2 h3
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d, rfl⟩ := fin_reg h1
    exact .q32 _ _ _ d _ _ _ _ _ h2 h3

theorem macroB_sound {op : IrOpView} (h : macroB op = true) : RegMacro.Ok op := by
  cases op with
  | macroOp => rw [macroB, Bool.and_eq_true] at h; exact .mk _ _ _ _ _ _ _ _ _ _ h.1 h.2
  | _ => cases h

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
    obtain ⟨f, rfl⟩ := fin_reg h1.2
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
  | macroOp => exact .regs (macroB_sound h)
  | _ => cases h

/-! ## Blocks -/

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

theorem rangeAll_sound {ir : PackedIrProg} {P : IrOpView → Bool} : ∀ (n pc : Nat), rangeAll ir P n pc = true →
    ∀ q, pc ≤ q → q < pc + n → P (ir.getSlot q) = true
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · rw [hq]; exact h.1
    · exact rangeAll_sound n _ h.2 q (by omega) (by omega)

theorem wholeB_sound {ir : PackedIrProg} {e q : Nat} (hw : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots) (h : wholeB ir e q = true) :
    X64ColdMacro.MacroIn ir e q := by
  unfold wholeB at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .inl h
  · split at h
    · rename_i toks ht
      exact .inr ⟨toks, X64ColdMacro.macro_sound hw wf hq ht, of_decide_eq_true h⟩
    · cases h

theorem wholeAll_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) {e : Nat} (hn : e ≤ ir.numSlots) : ∀ (n pc : Nat),
    wholeAll ir e n pc = true → ∀ q, pc ≤ q → q < pc + n → q < e → X64ColdMacro.MacroIn ir e q
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 h3 => by
    simp only [wholeAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · subst hq; exact wholeB_sound hw wf (by omega) h.1
    · exact wholeAll_sound hw wf hn n _ h.2 q (by omega) (by omega) h3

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
          exact .inr (.inr ⟨[tok], X64ColdMacro.fused_sound wf (by omega) ht⟩)
    · exact coldAll_sound hw wf hn n _ h.2 q (by omega) (by omega)

theorem closesB_sound {op : IrOpView} (h : closesB op = true) : X64Native.Closes op := by
  cases op <;> first | (cases h; done) | constructor

theorem nativeB_sound {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : nativeB op = true) :
    X64Native.NativeSlot op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have alu : ∀ {w32 isImm : Bool} {op : AluOp} {f : Fin 10} {src : Sbpf.Reg} {imm : Int32}, fusedOpOk w32 isImm op = true →
      (∀ r, aluSrc (aluView w32 isImm op f.val.toUInt8 src imm) = some r → r.toNat < 11) →
      X64Native.NativeSlot (aluView w32 isImm op f.val.toUInt8 src imm) := fun hok hs => by
    rcases aluView_cases hok _ _ _ with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r hs))
    · exact .op (.run (.div r hs))
  cases op with
  | alu64Imm op d imm =>
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    case inr =>
      rw [Bool.and_eq_true, beq_iff_eq (a := d)] at h
      obtain ⟨ho, rfl⟩ := h
      cases op <;> first | exact .addFrame imm | cases ho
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
    obtain ⟨f, rfl⟩ := fin_reg h1.2
    exact .fused w32 isImm op cond f src off a c h3 (fun hi => lt11 (by rw [hi] at h2; exact h2))
  | nop c =>
    refine .nop c ?_
    have h1 : c.toNat ≤ 1 := by simpa [nativeB] using h
    show (if c == 0 then 1 else c.toNat) = 1
    split
    · rfl
    · rename_i h0; have : c.toNat ≠ 0 := fun e => h0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp e)); omega
  | frameBump d => exact .bump d
  | checkedWindow ws wr base mo span =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have h2 : ws.toNat < 2 := by simpa [winSlotOk] using hw.1
    exact .window ws wr base mo span ((by omega : ws.toNat = 0 ∨ ws.toNat = 1).imp (UInt8.toNat_inj.mp ·) (UInt8.toNat_inj.mp ·))
  | macroOp =>
    replace h := Bool.and_eq_true _ _ |>.mp h
    rw [decide_eq_true_eq] at h
    exact .regs (macroB_sound h.1) h.2
  | _ => cases h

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
  have ud : ∀ {a : AluOp} {imm : Int32}, udivOk a imm = true → (∃ q, a = divOp false q) ∧ imm ≠ 0 := fun {a imm} h => by
    simp only [udivOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.elim (fun h => ⟨true, by cases a <;> first | rfl | cases h⟩) fun h => ⟨false, by cases a <;> first | rfl | cases h⟩, h.2⟩
  cases op with
  | alu64Imm op d imm =>
    simp only [guardOpB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    rcases h.2 with h | h
    · rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
      · exact .alu r (fun _ h => by cases h)
      · exact absurd (nt h) hn
    · obtain ⟨⟨q, rfl⟩, h0⟩ := ud h
      exact .alu (.udiv64 q f imm h0) (fun _ h => by cases h)
  | alu32Imm op d imm =>
    simp only [guardOpB, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases h with h | h
    · rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
      · exact .alu r (fun _ h => by cases h)
      · exact absurd (nt h) hn
    · obtain ⟨⟨q, rfl⟩, h0⟩ := ud h
      exact .alu (.udiv32 q f imm h0) (fun _ h => by cases h)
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
      (Bool.or_eq_true _ _ |>.mp h).elim (fun h => .fork (forkB_sound h)) fun h =>
        (Bool.or_eq_true _ _ |>.mp h).elim (fun h => .quot (quotB_sound h)) (pairB_sound wf hw)
  | _ => cases h


theorem branchyB_sound {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : branchyB op = true) : Branchy op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | jcc64Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.imm64 c d off imm (lt11 hw.1))
  | jcc32Imm c d off imm => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.imm32 c d off imm (lt11 hw.1))
  | jcc64Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.reg64 c d src off (lt11 hw.1.1) (lt11 hw.1.2))
  | jcc32Reg c d src off => simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact .jcc (.reg32 c d src off (lt11 hw.1.1) (lt11 hw.1.2))
  | fusedCmpBranch w32 isImm op cond d src off a c =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1.1.1.2
    exact .fused w32 isImm op cond f src off a c
  | _ => cases h

theorem trapB_sound {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : trapB op = true) : TrapOp op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have nt : ∀ {a : AluOp}, trapsOnDiv a = true → ¬ NoTrap a := fun {a} h => by cases a <;> first | exact fun h => h | cases h
  cases op with
  | ldx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg h
    exact .load w f src off (lt11 hw.2)
  | alu64Imm op d imm =>
    simp only [trapB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨hn, _⟩ | ⟨_, r⟩
    · exact absurd hn (nt h.2)
    · exact .div r (fun _ h => by cases h)
  | alu32Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨hn, _⟩ | ⟨_, r⟩
    · exact absurd hn (nt h)
    · exact .div r (fun _ h => by cases h)
  | alu64Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := false) (isImm := false) (op := op) hw.2 f src 0 with ⟨hn, _⟩ | ⟨_, r⟩
    · exact absurd hn (nt h)
    · exact .div r (fun _ h => by cases h; exact lt11 hw.1.2)
  | alu32Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := true) (isImm := false) (op := op) hw.2 f src 0 with ⟨hn, _⟩ | ⟨_, r⟩
    · exact absurd hn (nt h)
    · exact .div r (fun _ h => by cases h; exact lt11 hw.1.2)
  | _ => cases h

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

theorem hot_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (h : takesB ir plan i = false) : (hot ir (drvInp plan) i).2 = none := by
  unfold takesB at h
  cases i with
  | zero => rfl
  | succ k =>
    show (routeAt ir (drvInp plan) k _).map Prod.fst = none
    have h : routedAt ir (drvInp plan) k = false := by simpa using h
    unfold routeAt; rw [h]; rfl

#trjitt_verify_axioms guardOpB_sound
#trjitt_verify_axioms slotB_sound
#trjitt_verify_axioms nativeB_sound

end Trjitt.Backend.X64CoverCheck
