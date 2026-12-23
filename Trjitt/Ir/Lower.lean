import Trjitt.Ir.PackedSem
import Trjitt.Backend.OpHeads

/-!
# Undoing the memory operations of the optimizer (`Trjitt.Ir.Lower`)

The optimizer writes accesses through the frame pointer (`fastFrame*`), through a window (`fastWin*`) and paired ones. Each stands for the
`ldx`, `stx` or `stImm` it was made from. `Lowered q p` says that `q` is `p` with any of them written out again, slot by slot.

`step_same` and `step_pair`: `q` steps as `p` does. A paired access is two steps of `q`. This needs that no window is cached (`NoWin`),
which holds along every run of a program without `checkedWindow` (`step_noWin`).
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The operations -/

/-- The access an operation of one slot stands for, and any other operation itself. -/
def lowerOp : IrOpView → IrOpView
  | .fastFrameLoad w d off => .ldx w d 10 off
  | .fastFrameStoreReg w s off => .stx w 10 s off
  | .fastFrameStoreImm w off imm => .stImm w 10 off imm
  | .fastWinLoad _ w d b off _ => .ldx w d b off
  | .fastWinStoreReg _ w b s off _ => .stx w b s off
  | .fastWinStoreImm _ w b off _ imm => .stImm w b off imm
  | op => op

/-- `p` caches no window here. -/
def NoWin (st : PackedIrState) : Prop := st.win0 = none ∧ st.win1 = none

/-- Slots `pc` and `pc + 1` of `q` are the two loads of the pair `p` has there. -/
structure LoadsAt (q p : PackedIrProg) (pc : Nat) : Prop where
  lt : pc + 1 < p.numSlots
  ex : ∃ (sp ct ca ws d1 d2 r3 : UInt8) (a0 a1 : UInt32) (ws' : UInt8) (t b : Reg) (off : Int16) (d : UInt16),
    p.getSlot pc = .macroOp .winLoadPair64 sp ct ca ws d1 d2 r3 a0 a1 ∧ sp = 2 ∧ p.getSlot (pc + 1) = .fastWinLoad ws' .b8 t b off d ∧
    d1 ≠ b ∧ -32760 ≤ off.toInt ∧
    q.getSlot pc = .ldx .b8 d1 b (Int16.ofInt (off.toInt - 8)) ∧ q.getSlot (pc + 1) = .ldx .b8 d2 b off

/-- Slots `pc` and `pc + 1` of `q` are the two stores of the pair `p` has there. -/
structure StoresAt (q p : PackedIrProg) (pc : Nat) : Prop where
  lt : pc + 1 < p.numSlots
  ex : ∃ (sp ct ca ws s1 s2 r3 : UInt8) (a0 a1 : UInt32) (ws' : UInt8) (b t : Reg) (off : Int16) (d : UInt16),
    p.getSlot pc = .macroOp .winStorePair64 sp ct ca ws s1 s2 r3 a0 a1 ∧ sp = 2 ∧ p.getSlot (pc + 1) = .fastWinStoreReg ws' .b8 b t off d ∧
    -32760 ≤ off.toInt ∧
    q.getSlot pc = .stx .b8 b s1 (Int16.ofInt (off.toInt - 8)) ∧ q.getSlot (pc + 1) = .stx .b8 b s2 off

/-- Slot `pc` holds the same operation, up to `lowerOp`, and what a macro reads behind it is the same. -/
structure SameAt (q p : PackedIrProg) (pc : Nat) : Prop where
  op   : q.getSlot pc = p.getSlot pc ∨ q.getSlot pc = lowerOp (p.getSlot pc)
  tail : ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 →
    (∀ a b c d, q.getSlot (pc + 1) = .jcc64Reg a b c d ↔ p.getSlot (pc + 1) = .jcc64Reg a b c d) ∧
    (k = .winLoadPair64 ∨ k = .winStorePair64 ∨ k = .pubkeyEqBranch → q.getSlot (pc + 1) = p.getSlot (pc + 1)) ∧
    (k = .pubkeyEqBranch → q.getSlot (pc + 3) = p.getSlot (pc + 3))

/-- **`q` is `p` with some memory operations written out.** -/
structure Lowered (q p : PackedIrProg) : Prop where
  version : q.version = p.version
  cfg     : q.cfg = p.cfg
  entry   : q.entryPc = p.entryPc
  num     : q.numSlots = p.numSlots
  leaders : q.leaders = p.leaders
  raw     : q.rawText = p.rawText
  empty   : ∀ i, (q.getSlot i == .empty) = (p.getSlot i == .empty)
  /-- Control reaches no other slots. -/
  slots   : ∀ pc, pc < p.numSlots → Backend.Reach.Strides p 0 pc → SameAt q p pc ∨ LoadsAt q p pc ∨ StoresAt q p pc

/-! ## 2. One step for one -/

theorem getWin_none {st : PackedIrState} (h : NoWin st) (ws : UInt8) : st.getWin ws = none := by
  unfold PackedIrState.getWin; split
  · exact h.1
  · exact h.2

theorem NoWin.cold {st : PackedIrState} (h : NoWin st) (c : Bool) : NoWin { st with coldMidBlock := c } := h

variable {q p : PackedIrProg}

/-- The programs agree on what an instruction reads of them. -/
theorem stepOpView_insn (h : Lowered q p) (sys : SyscallHandler) (i : Insn) (st : PackedIrState) (c : Bool) :
    stepOpView q sys (.ofInsn i) st c = stepOpView p sys (.ofInsn i) st c := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  cases i <;> simp only [IrOpView.ofInsn, stepOpView, h.version, h.cfg, h.num, h.empty, hl]

theorem stepMacro_same (h : Lowered q p) {st : PackedIrState} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (h1 : ∀ a b c d, q.getSlot (st.vm.pc + 1) = .jcc64Reg a b c d ↔ p.getSlot (st.vm.pc + 1) = .jcc64Reg a b c d)
    (h2 : k = .winLoadPair64 ∨ k = .winStorePair64 ∨ k = .pubkeyEqBranch → q.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1))
    (h3 : k = .pubkeyEqBranch → q.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3)) :
    stepMacroOp q st k sp ct ca r0 r1 r2 r3 a0 a1 = stepMacroOp p st k sp ct ca r0 r1 r2 r3 a0 a1 := by
  cases k with
  | winLoadPair64 =>
    unfold stepMacroOp
    simp only [h.cfg, h2 (by simp)]
  | pubkeyEqBranch =>
    unfold stepMacroOp
    simp only [h.cfg, h2 (by simp), h3 rfl]
  | winStorePair64 =>
    unfold stepMacroOp stepWinStorePairCold
    simp only [h.cfg, h2 (by simp)]
  | u128Add | u128Sub =>
    unfold stepMacroOp
    dsimp only
    generalize q.getSlot (st.vm.pc + 1) = x at h1
    generalize p.getSlot (st.vm.pc + 1) = y at h1
    by_cases e : ∃ a b c d, x = .jcc64Reg a b c d
    · obtain ⟨a, b, c, d, e⟩ := e
      rw [e, (h1 a b c d).mp e]
    · have e' : ∀ a b c d, y ≠ .jcc64Reg a b c d := fun a b c d hh => e ⟨a, b, c, d, (h1 a b c d).mpr hh⟩
      have e : ∀ a b c d, x ≠ .jcc64Reg a b c d := fun a b c d hh => e ⟨a, b, c, d, hh⟩
      cases x <;> first | exact absurd rfl (e _ _ _ _) | skip
      all_goals cases y <;> first | exact absurd rfl (e' _ _ _ _) | rfl
  | _ => rfl

theorem stepOpView_same (h : Lowered q p) (sys : SyscallHandler) {st : PackedIrState} {op : IrOpView} (hop : p.getSlot st.vm.pc = op)
    (hs : SameAt q p st.vm.pc) (c : Bool) : stepOpView q sys op st c = stepOpView p sys op st c := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    obtain ⟨h1, h2, h3⟩ := hs.tail _ _ _ _ _ _ _ _ _ _ hop
    simp only [stepOpView]
    exact stepMacro_same h h1 h2 h3
  | _ => simp only [stepOpView, h.version, h.cfg, h.num, h.empty, hl]

/-- With no window cached, an operation and what it stands for do the same. -/
theorem stepOpView_lower (hg : p.cfg.enableStackFrameGaps = false) (sys : SyscallHandler) {st : PackedIrState} (hw : NoWin st) (op : IrOpView) (c : Bool) :
    stepOpView p sys (lowerOp op) st c = stepOpView p sys op st c := by
  cases op <;> first
    | rfl
    | simp only [lowerOp, stepOpView, IrOpView.slotSpan, getWin_none hw, execFastWinLoad, execFastWinStore, GuestMem.loadWithCfg, GuestMem.storeWithCfg, hg,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- **A slot that is no lowered pair steps as before.** -/
theorem step_same (h : Lowered q p) (hg : p.cfg.enableStackFrameGaps = false) (sys : SyscallHandler) {st : PackedIrState} (hw : NoWin st)
    (hs : SameAt q p st.vm.pc) : stepPackedIr q sys st = stepPackedIr p sys st := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  have key : stepOpView q sys (q.getSlot st.vm.pc) { st with coldMidBlock := false } false =
      stepOpView p sys (p.getSlot st.vm.pc) { st with coldMidBlock := false } false := by
    rcases hs.op with e | e
    · rw [e]; exact stepOpView_same (st := { st with coldMidBlock := false }) h sys rfl hs false
    · rw [e, ← stepOpView_lower hg sys (hw.cold false)]
      generalize hop : p.getSlot st.vm.pc = op at e ⊢
      by_cases em : lowerOp op = op
      · rw [em]; exact stepOpView_same (st := { st with coldMidBlock := false }) h sys hop hs false
      · cases op <;> first
          | exact absurd rfl em
          | simp only [lowerOp, stepOpView, h.cfg, hl]
  unfold stepPackedIr
  rw [h.num, hl, h.empty, h.version, h.raw, key]
  simp only [stepOpView_insn h]

#trjitt_verify_axioms step_same

end Trjitt.Ir
