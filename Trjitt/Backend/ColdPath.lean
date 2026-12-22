import Trjitt.Backend.ColdStepperProofs
import Trjitt.Ir.OperandWf

/-!
# The guest along a cold run

`ColdPath` is a run the pool took over one-unit slots, the window and frame forms of loads and stores, window checks and
frame bumps included. `slot_same` compares a slot's own step with the step of its word. A window check only fills a cache,
which the words do without; the two sides agree on everything but that cache.
-/

namespace Trjitt.Backend.ColdOp

open Trjitt.Sbpf Trjitt.Ir

set_option maxHeartbeats 1000000

/-- A slot that is one instruction to the guest: not a fused compare-and-branch, not a macro. -/
def unitSlot : IrOpView → Bool
  | .fusedCmpBranch .. | .macroOp .. => false
  | _ => true

/-- A slot that reads the window cache. -/
def readsWin : IrOpView → Bool
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | _ => false

inductive ColdPath (p : PackedIrProg) : Nat → List Token → Prop where
  | stop (pc) : ColdPath p pc []
  | next {pc stride tok rest} (lt : pc < p.numSlots) (dec : decodeColdIrSlot p pc false = .ok (stride, some tok))
      (unit : unitSlot (p.getSlot pc) = true) (tail : ColdPath p (pc + stride) rest) : ColdPath p pc (tok :: rest)

/-- **What an accepted run over one-unit slots appends**: a reference per slot but the last, and the end mark. -/
theorem path_of_success {p : PackedIrProg} {first last cost : Nat} (positive : 0 < cost)
    (plain : ∀ pc, first ≤ pc → pc < last → unitSlot (p.getSlot pc) = true) (n : Nat) (pool : ColdPool) (pc count : Nat)
    (lo : first ≤ pc) (ok : (ColdPool.appendRun.go p last cost pool pc count n).2 = true) :
    ∃ toks, ColdPath p pc toks ∧ count + toks.length + 1 = cost ∧
      Issued pool toks (ColdPool.appendRun.go p last cost pool pc count n).1 := by
  induction n generalizing pool pc count with
  | zero => contradiction
  | succ n ih =>
    rw [ColdPool.appendRun.go] at ok ⊢
    split
    · rename_i past
      simp [past, Nat.ne_of_gt positive] at ok
    · rename_i inside
      have hi : pc < last := by omega
      simp only [inside, ↓reduceIte] at ok
      cases h : decodeColdIrSlot p pc false with
      | error => simp [inline, h] at ok
      | ok a =>
        have hp : pc < p.numSlots := by
          unfold decodeColdIrSlot at h
          split at h
          · contradiction
          · omega
        rcases a with ⟨stride, pair⟩
        simp only [inline, h] at ok ⊢
        split
        · rename_i final
          simp only [final, ↓reduceIte] at ok
          split
          · rename_i debit
            simp only [Bool.and_eq_true, beq_iff_eq] at debit
            exact ⟨[], .stop pc, debit.1, .stop pool⟩
          · rename_i bad
            simp [bad] at ok
        · rename_i more
          simp only [more] at ok
          cases pair with
          | none => contradiction
          | some tok =>
            obtain ⟨w, lit⟩ := tok
            obtain ⟨rest, path, len, writes⟩ := ih ((pool.intern w lit).1.pushRef (pool.intern w lit).2) (pc + stride) (count + 1)
              (by omega) ok
            exact ⟨(w, lit) :: rest, .next hp h (plain pc lo hi) path, by simp only [List.length_cons]; omega, .next writes⟩

/-! ## One slot and its word -/

/-- The instruction a slot's word encodes, or none for the one-unit no-op. -/
def slotInsn : IrOpView → Option Insn
  | .alu64Imm op d i => some (.alu64Imm op d i)
  | .alu64Reg op d s => some (.alu64Reg op d s)
  | .alu32Imm op d i => some (.alu32Imm op d i)
  | .alu32Reg op d s => some (.alu32Reg op d s)
  | .lddw d v => some (.lddw d v)
  | .endian k d => some (.endian k d)
  | .ldx w d s o => some (.ldx w d s o)
  | .stx w d s o => some (.stx w d s o)
  | .stImm w d o i => some (.stImm w d o i)
  | .frameBump i => some (.alu64Imm .add 10 i)
  | .fastFrameLoad w d o => some (.ldx w d 10 o)
  | .fastFrameStoreReg w s o => some (.stx w 10 s o)
  | .fastFrameStoreImm w o i => some (.stImm w 10 o i)
  | .fastWinLoad _ w d b o _ => some (.ldx w d b o)
  | .fastWinStoreReg _ w b s o _ => some (.stx w b s o)
  | .fastWinStoreImm _ w b o _ i => some (.stImm w b o i)
  | _ => none

theorem int16_round (o : Int16) : Int16.ofInt o.toInt = o := by simp

/-- What `decodeColdIrSlot` made of a one-unit slot. -/
theorem slot_word {p : PackedIrProg} {pc stride : Nat} {tok : Token} (hu : unitSlot (p.getSlot pc) = true)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) :
    stride = (p.getSlot pc).slotStride ∧
    ((∃ i, slotInsn (p.getSlot pc) = some i ∧ encodeColdInsn p.version i = some tok) ∨
      (tok = (packColdWord coldOpcNop 0 0 0 0, none) ∧ ((∃ c, p.getSlot pc = .nop c ∧ c ≤ 1) ∨
        ∃ ws wr b o s, p.getSlot pc = .checkedWindow ws wr b o s))) := by
  unfold decodeColdIrSlot at dec
  split at dec
  · contradiction
  revert dec hu
  generalize p.getSlot pc = op
  intro hu dec
  cases op <;> simp only [unitSlot, Bool.false_eq_true] at hu <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, and_false, int16_round, beq_self_eq_true, ↓reduceIte] at dec
  case nop c =>
    obtain ⟨h1, h2⟩ := dec
    split at h2
    · rename_i hc
      cases h2
      exact ⟨h1.symm, .inr ⟨rfl, .inl ⟨c, rfl, hc⟩⟩⟩
    · cases h2
  case checkedWindow => exact ⟨dec.1.symm, .inr ⟨(Option.some.inj dec.2).symm, .inr ⟨_, _, _, _, _, rfl⟩⟩⟩
  case frameBump => exact ⟨dec.1.symm, .inl ⟨_, rfl, dec.2⟩⟩
  all_goals exact ⟨dec.1.symm, .inl ⟨_, rfl, dec.2⟩⟩

/-- The registers an operand-well-formed slot names exist. -/
def Regs11 : Insn → Prop
  | .alu64Reg _ d s | .alu32Reg _ d s | .ldx _ d s _ | .stx _ d s _ => d.toNat < 11 ∧ s.toNat < 11
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .lddw d _ | .endian _ d | .stImm _ d _ _ => d.toNat < 11
  | _ => True

theorem slot_regs {ver : Version} {n pc : Nat} {op : IrOpView} {i : Insn} (hw : op.operandOk ver n pc = true)
    (hi : slotInsn op = some i) : Regs11 i := by
  cases op <;> simp only [slotInsn, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    simp only [IrOpView.operandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hw <;>
    simp only [Regs11]
  all_goals first
    | omega
    | decide
    | (rcases hw with hw | ⟨⟨hw, -⟩, -⟩
       · omega
       · rw [hw]; decide)
    | exact ⟨by omega, by decide⟩
    | exact ⟨by decide, by omega⟩

theorem Regs11.fits {i : Insn} (h : Regs11 i) {ver : Version} {tok : Token} (he : encodeColdInsn ver i = some tok) : FitsNibbles i := by
  cases i <;> simp only [Regs11, FitsNibbles] at h ⊢ <;> first
    | omega
    | (simp only [encodeColdInsn, reduceCtorEq] at he)

/-- Two states that differ in the window cache at most. -/
def SameVm (s t : PackedIrState) : Prop := s.vm = t.vm ∧ s.coldMidBlock = false ∧ t.coldMidBlock = false

/-- Outcomes that agree up to the window cache. -/
def OutSame : PackedStepOutcome → PackedStepOutcome → Prop
  | .cont s, .cont t => SameVm s t
  | .halt c v, .halt c' v' => c = c' ∧ v = v'
  | _, _ => False

theorem outSame_cont {s t : PackedIrState} (h : SameVm s t) : OutSame (.cont s) (.cont t) := h
theorem outSame_halt {c : ExitCode} {v : VmState} : OutSame (.halt c v) (.halt c v) := ⟨rfl, rfl⟩

/-- An instruction does not look at the cache. -/
theorem insn_same (p : PackedIrProg) (sys : SyscallHandler) {i : Insn} {tok : Token} (he : encodeColdInsn p.version i = some tok)
    (vm : VmState) (a b c d : Option LiveWindow) : OutSame (stepOpView p sys (IrOpView.ofInsn i) ⟨vm, a, b, false⟩ false)
      (stepOpView p sys (IrOpView.ofInsn i) ⟨vm, c, d, false⟩ false) := by
  cases i <;> first
    | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
    | skip
  all_goals
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | exact outSame_cont ⟨rfl, rfl, rfl⟩
      | (split <;> first
          | exact outSame_halt
          | exact outSame_cont ⟨rfl, rfl, rfl⟩)

/-- **A slot steps as the instruction its word encodes.** -/
theorem slot_step (p : PackedIrProg) (sys : SyscallHandler) (hgap : p.cfg.enableStackFrameGaps = false) {op : IrOpView} {i : Insn}
    (hi : slotInsn op = some i) {st : PackedIrState} (hv : readsWin op = true → PackedIrStateValid st) :
    stepOpView p sys op st false = stepOpView p sys (IrOpView.ofInsn i) st false := by
  have hwin : readsWin op = true → ∀ ws lw, st.getWin ws = some lw → WinValid st.vm lw := fun h ws lw hl => by
    unfold PackedIrState.getWin at hl
    split at hl
    · exact (hv h).1 lw hl
    · exact (hv h).2 lw hl
  have hld : ∀ w a, st.vm.mem.loadWithCfg p.cfg w a = st.vm.mem.load w a := fun w a => by
    unfold GuestMem.loadWithCfg; simp [hgap]
  have hst : ∀ w a v, st.vm.mem.storeWithCfg p.cfg w a v = st.vm.mem.store w a v := fun w a v => by
    unfold GuestMem.storeWithCfg; simp [hgap]
  cases op <;> simp only [slotInsn, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;> try rfl
  case fastWinLoad ws w d b o dl =>
    have e := execFastWinLoad_eq_load { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) (hwin rfl ws) w b o dl
    simp only [IrOpView.ofInsn, stepOpView, hgap, Bool.false_eq_true, ↓reduceIte, hld]
    rw [e]; rfl
  case fastWinStoreReg ws w b r o dl =>
    have e := execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) (hwin rfl ws) w b o dl (st.vm.getReg r)
    simp only [IrOpView.ofInsn, stepOpView, hgap, Bool.false_eq_true, ↓reduceIte, hst]
    erw [e]; rfl
  case fastWinStoreImm ws w b o dl im =>
    have e := execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) (hwin rfl ws) w b o dl (sext32To64 im)
    simp only [IrOpView.ofInsn, stepOpView, hgap, Bool.false_eq_true, ↓reduceIte, hst]
    rw [e]; rfl

theorem nop_step (p : PackedIrProg) (sys : SyscallHandler) {c : UInt8} (hc : c ≤ 1) {st : PackedIrState} (hz : ¬ st.vm.cu ≤ 0) :
    stepOpView p sys (.nop c) st false =
      .cont { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, coldMidBlock := false } := by
  have h1 : ¬ st.vm.cu.toInt < ((1 : Nat) : Int) := by
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz; omega
  have e : Nat.max 1 c.toNat = 1 := Nat.max_eq_left hc
  show stepMacroCond st (Nat.max 1 c.toNat) _ _ = _
  unfold stepMacroCond
  rw [e, show Nat.max 1 1 = 1 from rfl]
  dsimp only
  rw [ite_eq_right h1, ite_eq_left (Nat.le_refl 1)]
  rfl

theorem token_step (p : PackedIrProg) (sys : SyscallHandler) (tok : Token) {s : PackedIrState} (hc : s.coldMidBlock = false)
    (hz : ¬ s.vm.cu ≤ 0) : stepToken p sys tok s false = stepOpView p sys (decodeCold tok) s false := by
  have e : ({ s with coldMidBlock := false } : PackedIrState) = s := by rw [← hc]
  unfold stepToken
  rw [ite_eq_right hz, e]

theorem packed_step (p : PackedIrProg) (sys : SyscallHandler) {t : PackedIrState} (hc : t.coldMidBlock = false) (hz : ¬ t.vm.cu ≤ 0)
    (lt : t.vm.pc < p.numSlots) : stepPackedIr p sys t = stepOpView p sys (p.getSlot t.vm.pc) t false := by
  have e : ({ t with coldMidBlock := false } : PackedIrState) = t := by rw [← hc]
  unfold stepPackedIr
  rw [ite_eq_right hz, ite_eq_right (Nat.not_le.mpr lt), e]
  exact ite_eq_right (by rw [hc]; simp)

theorem check_step (p : PackedIrProg) (sys : SyscallHandler) {op : IrOpView}
    (h : ∃ ws wr b o n, op = .checkedWindow ws wr b o n) (t : PackedIrState) : ∃ t', stepOpView p sys op t false = .cont t' ∧
      t'.vm = { t.vm with cu := t.vm.cu - 1, pc := t.vm.pc + 1 } ∧ t'.coldMidBlock = false := by
  obtain ⟨ws, wr, b, o, n, rfl⟩ := h
  refine ⟨_, rfl, ?_, ?_⟩ <;> (unfold PackedIrState.setWin; split <;> rfl)

theorem nop_word : decodeCold (packColdWord coldOpcNop 0 0 0 0, none) = .nop 1 := by decide +kernel

/-- **One slot of a run against its word**: the same exit, or states that differ in the window cache at most. -/
theorem slot_same {p : PackedIrProg} (sys : SyscallHandler) (hop : OperandWf p) (hgap : p.cfg.enableStackFrameGaps = false)
    {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots) (hu : unitSlot (p.getSlot pc) = true)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) {s t : PackedIrState} (h : SameVm s t) (hpc : t.vm.pc = pc)
    (hv : readsWin (p.getSlot pc) = true → PackedIrStateValid t) :
    OutSame (stepToken p sys tok s false) (stepPackedIr p sys t) := by
  obtain ⟨h1, h2, h3⟩ := h
  subst hpc
  by_cases hz : t.vm.cu ≤ 0
  · rw [stepPackedIr_cu_le_zero p sys t hz]
    unfold stepToken
    rw [h1, ite_eq_left hz]; exact outSame_halt
  have hz' : ¬ s.vm.cu ≤ 0 := by rw [h1]; exact hz
  rw [token_step p sys tok h2 hz', packed_step p sys h3 hz lt]
  obtain ⟨-, hw⟩ := slot_word hu dec
  rcases hw with ⟨i, hi, he⟩ | ⟨rfl, hn⟩
  · have hr := slot_regs (hop _ lt) hi
    rw [decode_encodeColdInsn _ _ (hr.fits he) he, slot_step p sys hgap hi hv]
    obtain ⟨vm, a, b, k⟩ := s
    obtain ⟨vm', c, d, k'⟩ := t
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    exact insn_same p sys he vm a b c d
  · rw [nop_word, nop_step p sys (by decide) hz']
    rcases hn with ⟨c', e, hc⟩ | ⟨ws, wr, bs, o, sp, e⟩
    · rw [e, nop_step p sys hc hz, h1]; exact outSame_cont ⟨rfl, rfl, rfl⟩
    · obtain ⟨t', e1, e2, e3⟩ := check_step p sys ⟨ws, wr, bs, o, sp, e⟩ t
      rw [e1, h1]
      exact outSame_cont ⟨e2.symm, rfl, e3⟩

/-- What a word of a run does to the pc and the meter. -/
def Moved (pc stride : Nat) (s : PackedIrState) : PackedStepOutcome → Prop
  | .cont t => ¬ s.vm.cu ≤ 0 ∧ t.vm.pc = pc + stride ∧ t.vm.cu = s.vm.cu - 1
  | .halt .. => True
  | _ => False

theorem moved_cont {pc stride : Nat} {s t : PackedIrState} (h : ¬ s.vm.cu ≤ 0) (h1 : t.vm.pc = pc + stride) (h2 : t.vm.cu = s.vm.cu - 1) :
    Moved pc stride s (.cont t) := ⟨h, h1, h2⟩
theorem moved_halt {pc stride : Nat} {s : PackedIrState} {c : ExitCode} {v : VmState} : Moved pc stride s (.halt c v) := trivial

theorem insn_moved (p : PackedIrProg) (sys : SyscallHandler) {i : Insn} {tok : Token} (he : encodeColdInsn p.version i = some tok)
    {s : PackedIrState} (hz : ¬ s.vm.cu ≤ 0) : Moved s.vm.pc i.slots s (stepOpView p sys (IrOpView.ofInsn i) s false) := by
  cases i <;> first
    | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
    | skip
  all_goals
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | exact moved_cont hz rfl rfl
      | (split <;> first
          | exact moved_halt
          | exact moved_cont hz rfl rfl)

/-- A word moves the guest to the next slot and charges one unit. -/
theorem slot_moved {p : PackedIrProg} (sys : SyscallHandler) (hop : OperandWf p)
    {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots) (hu : unitSlot (p.getSlot pc) = true)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) {s : PackedIrState} (hpc : s.vm.pc = pc) (hc : s.coldMidBlock = false) :
    Moved pc stride s (stepToken p sys tok s false) := by
  obtain ⟨hs, hw⟩ := slot_word hu dec
  subst hpc
  by_cases hz : s.vm.cu ≤ 0
  · unfold stepToken; rw [ite_eq_left hz]; exact moved_halt
  rw [token_step p sys tok hc hz]
  rcases hw with ⟨i, hi, he⟩ | ⟨rfl, hn⟩
  · have hst : stride = i.slots := by
      rw [hs]
      revert hi
      generalize p.getSlot s.vm.pc = op
      intro hi
      cases op <;> simp only [slotInsn, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;> rfl
    rw [decode_encodeColdInsn _ _ ((slot_regs (hop _ lt) hi).fits he) he, hst]
    exact insn_moved p sys he hz
  · have h1 : stride = 1 := by
      rw [hs]
      rcases hn with ⟨c', e, -⟩ | ⟨ws, wr, bs, o, sp, e⟩ <;> rw [e] <;> rfl
    rw [nop_word, nop_step p sys (by decide) hz, h1]
    exact moved_cont hz rfl rfl

#trjitt_verify_axioms path_of_success
#trjitt_verify_axioms slot_same
#trjitt_verify_axioms slot_moved

end Trjitt.Backend.ColdOp
