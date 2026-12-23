import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64ColdBroke
import Trjitt.Backend.X64WindowGuard
import Trjitt.Backend.X64PubkeyCold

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

theorem coldKeyAll_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) (hg : ir.cfg.enableStackFrameGaps = false) {e : Nat} (hn : e ≤ ir.numSlots) :
    ∀ (n pc : Nat), coldKeyAll ir n pc = true → ∀ q, pc ≤ q → q < pc + n ∧ q < e → X64ColdMacro.ColdSlot ir q
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    simp only [coldKeyAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · subst hq
      rcases Bool.or_eq_true _ _ |>.mp h.1 with h | h
      · exact coldAll_sound hw wf hn 1 q (by simp only [coldAll, h, Bool.and_self]) q (Nat.le_refl _) ⟨by omega, h2.2⟩
      · obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp h
        exact .inr (.inr ⟨toks, X64ColdMacro.pubkey_sound hw wf hg (by omega) ht⟩)
    · exact coldKeyAll_sound hw wf hg hn n _ h.2 q (by omega) (by omega)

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

theorem costTo_eq {ir : PackedIrProg} {e : Nat} : ∀ (n pc : Nat), e - pc < n → costTo ir e n pc = blockCuSum ir pc e
  | 0, _, h => by omega
  | n + 1, pc, h => by
    unfold costTo
    by_cases hlt : pc < e
    · have hp := (ir.getSlot pc).slotStride_pos
      rw [ite_eq_left hlt, blockCuSum_of_lt ir hlt, costTo_eq n _ (by omega)]
    · rw [ite_eq_right hlt, blockCuSum_of_ge ir (Nat.le_of_not_lt hlt)]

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

/-! ## Certificates -/

theorem passesB_sound {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} {cs cs' : List Cert} (h : passesB xmm pc op cs cs' = true) :
    Passes xmm pc op cs cs' := fun c hc => by
  have := List.all_eq_true.mp h c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Option.all_eq_true, bne_iff_ne, ne_eq] at this
  exact this.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) id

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

theorem slotQ_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {q : Nat} (hp : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots)
    (h : (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q (ir.getSlot q) &&
      slotCertB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certTable ir plan) q (ir.getSlot q)) = true) :
    SlotQ ir plan fast q (ir.getSlot q) := by
  rw [Bool.and_eq_true] at h
  refine ⟨slotB_sound (wf q hq) h.1, ?_⟩
  have h2 := h.2
  unfold slotCertB at h2
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at h2
  exact h2.imp id fun ⟨h3, h4⟩ => ⟨h3.imp (guardOpB_sound hp (wf q hq)) (Or.imp (branchyB_sound (wf q hq)) (trapB_sound (wf q hq))), passesB_sound h4⟩

theorem simpleB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {q : Nat} (hp : PackedIrWf ir) (wf : OperandWf ir) (hq : q < ir.numSlots)
    (h : simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certTable ir plan) q (ir.getSlot q) = true) :
    Simple ir plan fast (SlotQ ir plan fast) q := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .inl (slotQ_sound hp wf hq h)
  · rw [Bool.and_eq_true] at h
    exact .inr ⟨mirrorB_sound h.1, passesB_sound h.2⟩

/-! ## Guarded slices -/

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

theorem saveB_sound {x ws : UInt8} {gs : List WindowGuardPlan} (h : saveB x ws gs = true) :
    x = 0 ∨ (7 ≤ x.toNat ∧ x.toNat < 16) ∧ ∃ g ∈ gs, g.winSlot = ws := by
  unfold saveB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩

theorem replayB_sound {ir : PackedIrProg} (hw : PackedIrWf ir) (wf : OperandWf ir) {s e : Nat} (hn : e ≤ ir.numSlots) (h : replayB ir s e = true) :
    (runTakes ir s e 0 = true ∧ ∀ q, s ≤ q → q < e → X64ColdMacro.MacroIn ir e q) ∨
      (runTakes ir s e 0 = false ∧ ∀ q, Strides ir s q → q < e → Pairless (ir.getSlot q) ∨ ∃ i t, X64ColdMacro.PairAt ir q i t) := by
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

theorem headB_eq (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) : headB ir plan i sl = headOnly ir plan i sl := by
  have h1 : (slRoute ir plan i sl).isNone = !(opensB plan i sl && routedAt ir (drvInp plan) i) := by
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, route_none, Bool.not_eq_true']
  have h2 : (slBody ir plan i sl).isNone = !(opensB plan i sl && takesB ir plan i) := by
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, body_none, Bool.not_eq_true']
  unfold headB headOnly
  rw [h1, h2, Bool.and_assoc, Bool.and_assoc]

theorem stopB_eq (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (g1 : Option WindowGuardPlan) (sl : MachSlice) :
    stopB ir plan i g1 sl = guardStop ir plan i g1 sl := by
  unfold stopB guardStop; rw [headB_eq]

theorem checksB_sound {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (hk : slKind ir plan i sl = match g1 with
      | none => .guarded1 g0
      | some g => .guarded2 g0 g) (h : checksB ir plan (certTable ir plan) sl g0 g1 = true) : HeadOk ir plan i sl g0 g1 := by
  simp only [checksB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Option.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h9⟩ := h
  exact
    { kind := by cases g1 <;> exact hk
      differ := h1, first := h2.imp id servesB_sound
      second := fun g hg => (h3 g hg).imp id servesB_sound, save0 := saveB_sound h4, save1 := saveB_sound h5, apart := h6
      slot := fun g hg => (h9 g hg).1.1.1
      base := fun g hg => by have := (h9 g hg).1.1.2; simpa [rregOk] using this
      span := fun g hg => ⟨(h9 g hg).1.2, (h9 g hg).2⟩ }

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
  obtain ⟨hc, h7, h8, h10, h11, h12, h13, h14, h15, h16, h18, h19⟩ := h
  obtain ⟨w1, w2⟩ := walkTo_sound _ _ h12
  have at_ : ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl → _ := fun q hq hlt => by
    have := w2 q hq hlt
    simp only [guardSlotB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  exact
    { toHeadOk := checksB_sound hk hc
      edge := fun hr => by
        rcases h18 with h18 | h18
        · exact absurd (route_none.mpr h18) hr
        · exact edgeB_sound wf h18.1 h18.2
      bare := fun hb => by
        rcases h19 with h19 | h19
        · exact absurd (body_none.mpr h19) hb
        · exact List.isEmpty_iff.mp h19
      head := fun hg hs => h7.resolve_left (by rw [hg]; simp only [Option.isNone_none, Bool.true_and]; rw [hs]; decide)
      notFit := fun hg hb hr hx hs => by
        have h8 := (h8.resolve_left (by rw [← Bool.and_eq_true, route_none.mp hr]; decide)).resolve_left
          (by rw [← Bool.and_eq_true, body_none.mp hb]; decide)
        subst hg
        simp only [Option.isNone_none, Bool.true_and, hx, beq_self_eq_true, hs] at h8
        exact h8
      lt := h10, le := h11, lands := w1
      ops := fun q hq hlt => (at_ q hq hlt).1.imp (Or.imp (guardOpB_sound hw (wf q (by omega))) (trapB_sound (wf q (by omega)))) mirrorB_sound
      bases := fun g hg q hq hlt => ((at_ q hq (by omega)).2.1.resolve_left (by omega)) g hg
      scan := fun q hq hlt => ⟨fun hc => (at_ q hq hlt).2.2.1.1.resolve_left (by rw [hc]; decide),
        fun hc => (at_ q hq hlt).2.2.1.2.resolve_left (by rw [hc]; decide)⟩
      passes := fun q hq hlt => passesB_sound (at_ q hq hlt).2.2.2
      mend := fun c hc => h13 c hc
      repair := fun f hf => h14 f hf
      linear := h15, replay := replayB_sound hw wf (by omega) h16 }

theorem pubkeyB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} {sl : MachSlice} {g0 g1 : WindowGuardPlan} (hw : PackedIrWf ir)
    (hk : slKind ir plan i sl = .guarded2 g0 g1) (h : pubkeyB ir plan (certTable ir plan) fast i sl g0 g1 = true) : PubkeyOk ir plan i fast sl g0 g1 := by
  simp only [pubkeyB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact
    { toHeadOk := checksB_sound (g1 := some g1) hk h2
      body := body_none.mpr (by cases ho : opensB plan i sl <;> simp_all)
      route := route_none.mpr (by cases ho : opensB plan i sl <;> simp_all)
      op := by
        split at h1
        · rename_i e1 e2 e3
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          obtain ⟨⟨rfl, rfl⟩, ⟨rfl, k1⟩, ⟨rfl, k2⟩, k3, k4⟩ := h1
          exact ⟨_, _, _, _, e1, ⟨_, _, _, _, e2, k1⟩, ⟨_, _, _, _, e3, k2⟩, k3, k4⟩
        · cases h1
      stop := h4, last := h5, bare := X64ColdMacro.windowlessB_sound hw h6, certs := h7, repair := h8 }

theorem sliceB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} (hw : PackedIrWf ir) (wf : OperandWf ir) {sl : MachSlice}
    (hn : sl.endPc.toNat ≤ ir.numSlots) (h6 : sliceB ir plan (certTable ir plan) fast i sl = true) : SliceOk ir plan i fast (SlotQ ir plan fast) sl := by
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
    rcases Bool.or_eq_true _ _ |>.mp h6 with h6 | h6
    case inr => exact .pubkey g g' (pubkeyB_sound hw hk h6)
    have G := guardB_sound (g1 := some g') hw wf (by omega) hk h6
    exact .guarded g (some g') G fun q hq hlt => by
      have := hq.le
      have e : guardStop ir plan i (some g') sl = sl.endPc.toNat := rfl
      omega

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
    exact .cons sl l (sliceB_sound hw wf (by omega) h6) h3 h4 (walkTo_sound _ _ h5).1 ih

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

/-! ## Indirect calls -/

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
        exact .inl ⟨hs, fun q hq hlt => simpleB_sound wf.toPackedIrWf wf.operands (by omega) (walkAll_sound _ _ h3 q hq hlt)⟩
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
      · exact .inr (.inl ⟨fun pc a b => coldKeyAll_sound wf.toPackedIrWf wf.operands wf.noGaps hv.2.1 _ _ h5 pc a ⟨by omega, b⟩, h6⟩)
      · obtain ⟨w1, w2⟩ := walkTo_sound _ _ h6
        exact .inr (.inr ⟨by simpa using h5, w1, fun q hq hlt =>
          (Bool.or_eq_true _ _ ▸ w2 q hq hlt : _ ∨ _).imp (nativeB_sound (wf.operands q (by omega))) fun h => (Bool.or_eq_true _ _ ▸ h : _ ∨ _).imp closesB_sound fun h =>
            (Bool.or_eq_true _ _ ▸ h : _ ∨ _).imp X64ColdMacro.pairAtB_sound id⟩)
  exact ⟨⟨wf, canon, h.1, fits, h.2.1, fixed, fun i hi => (key i hi).1, midB_sound h.2.2.2⟩, fun i hi => (key i hi).2⟩

#trjitt_verify_axioms midB_sound
#trjitt_verify_axioms edgeB_sound
#trjitt_verify_axioms guardB_sound
#trjitt_verify_axioms pubkeyB_sound
#trjitt_verify_axioms slicesB_sound
#trjitt_verify_axioms slotB_sound
#trjitt_verify_axioms spinB_sound
#trjitt_verify_axioms nativeB_sound
#trjitt_verify_axioms covered_of_check

end Trjitt.Backend.X64CoverCheck
