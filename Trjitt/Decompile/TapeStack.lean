-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeDag
import Trjitt.Decompile.FissionTapeMem
import Trjitt.Decompile.SymStep
import Trjitt.Backend.FrameGuest

/-!
# Steps of code that works on registers and the stack

`Goes`: what a run does next, when the machine errs or goes on. One rule for every kind of instruction that the code of a path has,
with the stack as a function from offsets to bytes (`stk`).
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert
open Trjitt.Backend.FrameGuest (load_stack store_stack)

/-- The stack, by offset. -/
def stk (s : VmState) : Mem := fun j => s.mem.stack.data.get! j

/-- What stays true of the machine: eleven registers, and a stack of 64 frames at its place. -/
structure Sane (s : VmState) : Prop where
  regs : RegsWf s
  base : s.mem.stack.vaddr = 0x200000000
  size : s.mem.stack.data.size = stackLen
  wr   : s.mem.stack.writable = true

/-- What a run does next, when the machine errs or goes on to `s'`. -/
def Goes (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState) (P : VmState → Prop) : Prop :=
  (∃ c s', stepInsn prog sys s = .halt c s' ∧ c ≠ .ok) ∨ ∃ s', stepInsn prog sys s = .cont s' ∧ P s'

variable {prog : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {P : VmState → Prop}

theorem Goes.of_step (h : ¬ s.cu ≤ 0 → ¬ s.pc ≥ prog.numSlots → Goes prog sys s P) : Goes prog sys s P := by
  by_cases h1 : s.cu ≤ 0
  · exact .inl ⟨_, _, by unfold stepInsn; rw [ite_eq_left h1], by decide⟩
  by_cases h2 : s.pc ≥ prog.numSlots
  · exact .inl ⟨_, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_left h2], by decide⟩
  exact h h1 h2

theorem Goes.mono {Q : VmState → Prop} (h : Goes prog sys s P) (f : ∀ s', P s' → Q s') : Goes prog sys s Q :=
  h.imp id fun ⟨s', h1, h2⟩ => ⟨s', h1, f s' h2⟩

/-- A run from `s` of at most `n` steps that ends well, in `sF`. -/
def Ends (prog : VerifiedProgram) (sys : SyscallHandler) (n : Nat) (s sF : VmState) : Prop := runFuel prog sys n s = .halt .ok sF

theorem Ends.goes {n : Nat} {sF : VmState} (h : Ends prog sys n s sF) (g : Goes prog sys s P) : ∃ m s', n = m + 1 ∧ P s' ∧ Ends prog sys m s' sF := by
  unfold Ends at h ⊢
  cases n with
  | zero => simp [runFuel] at h
  | succ m =>
    rw [runFuel] at h
    rcases g with ⟨c, s', e, hc⟩ | ⟨s', e, hp⟩
    · rw [e] at h
      simp only [StepOutcome.halt.injEq] at h
      exact absurd h.1 hc
    · rw [e] at h
      exact ⟨m, s', rfl, hp, h⟩

/-! ## The stack as bytes -/

theorem get_fits {rg : MemRegion} {a len : UInt64} {o : Nat} (hv : rg.vaddr = 0x200000000) (ha : a.toNat = stackAt + o) (hf : o + len.toNat ≤ rg.data.size) :
    rg.offsetOf a len = some o := by
  have e2 : (0x200000000 : UInt64).toNat = 0x200000000 := by decide
  unfold stackAt at ha
  have h1 : a ≥ rg.vaddr := by rw [hv]; show (0x200000000 : UInt64) ≤ a; rw [UInt64.le_iff_toNat_le, e2]; omega
  have h2 : (a - rg.vaddr).toNat = o := by rw [hv, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e2]; omega), e2]; omega
  unfold MemRegion.offsetOf
  rw [ite_eq_left h1]
  simp only [h2, ite_eq_left hf]

theorem region_read (r : MemRegion) (w : MemWidth) (o : Nat) : readRegionBytes r w o = readM (fun j => r.data.get! j) o w := by
  have e : readRegionBytes r w o = readInput r.data w o := by cases w <;> rfl
  rw [e]
  exact (readInput_is _ _ _).eq (readM_is _ _ _)

theorem stack_load (h : Sane s) (hg : prog.cfg.enableStackFrameGaps = false) {w : MemWidth} {a : UInt64} {o : Nat} (ha : a.toNat = stackAt + o)
    (hf : o + w.bytes.toNat ≤ stackLen) : s.mem.loadWithCfg prog.cfg w a = some (readM (stk s) o w) := by
  rw [load_stack hg (get_fits h.base ha (by rw [h.size]; exact hf)), region_read]; rfl

theorem selByte_byteOf (v : UInt64) (i : Nat) : Sym.selByte v i = byteOf v i := by
  unfold Sym.selByte byteOf
  apply UInt8.toNat.inj
  have : (255 : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A load that misses the stack does not depend on it. -/
theorem load_beside {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) {m : GuestMem} {r : MemRegion} {w : MemWidth} {a : UInt64} (h1 : m.stack.offsetOf a w.bytes = none) (h2 : r.offsetOf a w.bytes = none) :
    m.loadWithCfg cfg w a = ({ m with stack := r } : GuestMem).loadWithCfg cfg w a := by
  unfold GuestMem.loadWithCfg GuestMem.load
  simp only [hg, Bool.not_false, ite_true, h1, h2]

theorem low_misses {r : MemRegion} (h : r.vaddr = 0x200000000) {a len : UInt64} (ha : a < 0x200000000) : r.offsetOf a len = none := by
  unfold MemRegion.offsetOf
  rw [h, ite_eq_right (UInt64.not_le.mpr ha)]

theorem write_bytes (d : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) (hf : o + w.bytes.toNat ≤ d.size) :
    (fun j => (writeBytesLE d o w v).get! j) = writeM (fun j => d.get! j) o w v := by
  funext j
  rw [Sym.writeBytesLE_get! _ _ _ _ _ hf, selByte_byteOf]
  rfl

/-- The state after a store to the stack. -/
def stored (s : VmState) (o : Nat) (w : MemWidth) (v : UInt64) (pc : Nat) : VmState :=
  { s with cu := s.cu - 1, mem := writeRegionBytes s.mem .stack o w v, pc := pc }

theorem stored_sane (h : Sane s) {o : Nat} {w : MemWidth} {v : UInt64} {pc : Nat} : Sane (stored s o w v pc) where
  regs := h.regs
  base := h.base
  size := by show (writeBytesLE s.mem.stack.data o w v).size = _; rw [writeBytesLE_size]; exact h.size
  wr := h.wr

theorem stored_stk (h : Sane s) {o : Nat} {w : MemWidth} {v : UInt64} {pc : Nat} (hf : o + w.bytes.toNat ≤ stackLen) :
    stk (stored s o w v pc) = writeM (stk s) o w v := write_bytes _ _ _ _ (by rw [h.size]; exact hf)

theorem stack_store (h : Sane s) (hg : prog.cfg.enableStackFrameGaps = false) {w : MemWidth} {a v : UInt64} {o : Nat} (ha : a.toNat = stackAt + o)
    (hf : o + w.bytes.toNat ≤ stackLen) : s.mem.storeWithCfg prog.cfg w a v = some (writeRegionBytes s.mem .stack o w v) :=
  store_stack hg h.wr (get_fits h.base ha (by rw [h.size]; exact hf))

/-- An address `off` bytes from `n`, where nothing wraps. -/
theorem add_off {x : UInt64} {off : Int16} {n : Nat} (h : x.toNat = n) (h1 : 0 ≤ (n : Int) + off.toInt) (h2 : n + 32768 < 2 ^ 64) : (x + offU off).toNat = ((n : Int) + off.toInt).toNat := by
  have hlo : -32768 ≤ off.toInt := off.toBitVec.le_toInt
  have hhi : off.toInt < 32768 := off.toBitVec.toInt_lt
  have e : offU off = ⟨BitVec.ofInt 64 off.toInt⟩ := rfl
  have : (x + offU off).toNat = (x.toBitVec + BitVec.ofInt 64 off.toInt).toNat := by rw [e]; rfl
  rw [this, BitVec.toNat_add, BitVec.toNat_ofInt]
  have : x.toBitVec.toNat = n := h
  rw [this]
  omega

/-! ## The rules -/

theorem getReg_cu (s : VmState) (c : Int64) (r : Reg) : ({ s with cu := c } : VmState).getReg r = s.getReg r := rfl

/-- The state after an instruction that only sets a register. -/
def wrote (s : VmState) (d : Reg) (v : UInt64) (pc : Nat) : VmState := { s.setReg d v with pc := pc, cu := s.cu - 1 }

theorem wrote_sane (h : Sane s) {d : Reg} {v : UInt64} {pc : Nat} : Sane (wrote s d v pc) :=
  ⟨by have := h.regs; simpa [wrote, RegsWf, VmState.setReg] using this, h.base, h.size, h.wr⟩

theorem wrote_self (h : Sane s) {d : Reg} (hd : d.toNat < 11) {v : UInt64} {pc : Nat} : (wrote s d v pc).getReg d = v :=
  vmState_getReg_setReg_self _ _ _ (by have := h.regs; unfold RegsWf at this; omega)

theorem wrote_ne {d r : Reg} (h : r ≠ d) {v : UInt64} {pc : Nat} : (wrote s d v pc).getReg r = s.getReg r := vmState_getReg_setReg_ne _ _ _ _ h

variable (hver : prog.version = .v0) (hgap : prog.cfg.enableStackFrameGaps = false)

section
include hver

theorem goes_alu64Imm {op : AluOp} {d : Reg} {imm : Int32} (hi : prog.insns[s.pc]! = some (.alu64Imm op d imm))
    (h : ∀ v, evalAlu64 .v0 op true (s.getReg d) (sext32To64 imm) = some v → P (wrote s d v (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    cases hv : evalAlu64 .v0 op true (s.getReg d) (sext32To64 imm) with
    | none => exact .inl ⟨.divByZeroOrOverflow, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, by decide⟩
    | some v => exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, h v hv⟩

theorem goes_alu64Reg {op : AluOp} {d r : Reg} (hi : prog.insns[s.pc]! = some (.alu64Reg op d r))
    (h : ∀ v, evalAlu64 .v0 op false (s.getReg d) (s.getReg r) = some v → P (wrote s d v (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    cases hv : evalAlu64 .v0 op false (s.getReg d) (s.getReg r) with
    | none => exact .inl ⟨.divByZeroOrOverflow, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, by decide⟩
    | some v => exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, h v hv⟩

theorem goes_alu32Imm {op : AluOp} {d : Reg} {imm : Int32} (hi : prog.insns[s.pc]! = some (.alu32Imm op d imm))
    (h : ∀ v, evalAlu32 .v0 op true (s.getReg d) (sext32To64 imm) = some v → P (wrote s d v (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    cases hv : evalAlu32 .v0 op true (s.getReg d) (sext32To64 imm) with
    | none => exact .inl ⟨.divByZeroOrOverflow, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, by decide⟩
    | some v => exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, h v hv⟩

theorem goes_alu32Reg {op : AluOp} {d r : Reg} (hi : prog.insns[s.pc]! = some (.alu32Reg op d r))
    (h : ∀ v, evalAlu32 .v0 op false (s.getReg d) (s.getReg r) = some v → P (wrote s d v (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    cases hv : evalAlu32 .v0 op false (s.getReg d) (s.getReg r) with
    | none => exact .inl ⟨.divByZeroOrOverflow, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, by decide⟩
    | some v => exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [hver, getReg_cu, hv]; rfl, h v hv⟩
end

theorem goes_endian {k : EndianKind} {d : Reg} (hi : prog.insns[s.pc]! = some (.endian k d)) (h : P (wrote s d (evalEndian k (s.getReg d)) (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

theorem goes_lddw {d : Reg} {c : UInt64} (hi : prog.insns[s.pc]! = some (.lddw d c)) (h : P (wrote s d c (s.pc + 2))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

/-- A load: what it gives, if it gives anything. -/
theorem goes_ldx {w : MemWidth} {d r : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.ldx w d r off))
    (h : ∀ v, s.mem.loadWithCfg prog.cfg w (s.getReg r + offU off) = some v → P (wrote s d v (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    have e : (s.getReg r + Int64.toUInt64 (Int64.ofInt off.toInt)) = s.getReg r + offU off := rfl
    cases hv : s.mem.loadWithCfg prog.cfg w (s.getReg r + offU off) with
    | none => exact .inl ⟨.accessViolation, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [getReg_cu, e, hv]; rfl, by decide⟩
    | some v => exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [getReg_cu, e, hv]; rfl, h v hv⟩

section
include hgap

theorem goes_ldx_stack {w : MemWidth} {d r : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.ldx w d r off)) (hs : Sane s) {o : Nat}
    (ha : (s.getReg r + offU off).toNat = stackAt + o) (hf : o + w.bytes.toNat ≤ stackLen) (h : P (wrote s d (readM (stk s) o w) (s.pc + 1))) : Goes prog sys s P :=
  goes_ldx hi fun v hv => by rw [stack_load hs hgap ha hf] at hv; cases hv; exact h

theorem goes_stx {w : MemWidth} {d r : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.stx w d r off)) (hs : Sane s) {o : Nat}
    (ha : (s.getReg d + offU off).toNat = stackAt + o) (hf : o + w.bytes.toNat ≤ stackLen) (h : P (stored s o w (s.getReg r) (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    have e : (s.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt)) = s.getReg d + offU off := rfl
    refine .inr ⟨_, ?_, h⟩
    unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]
    simp only [getReg_cu, e, stack_store (v := s.getReg r) hs hgap ha hf]; rfl

theorem goes_stImm {w : MemWidth} {d : Reg} {off : Int16} {imm : Int32} (hi : prog.insns[s.pc]! = some (.stImm w d off imm)) (hs : Sane s) {o : Nat}
    (ha : (s.getReg d + offU off).toNat = stackAt + o) (hf : o + w.bytes.toNat ≤ stackLen) (h : P (stored s o w (sext32To64 imm) (s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    have e : (s.getReg d + Int64.toUInt64 (Int64.ofInt off.toInt)) = s.getReg d + offU off := rfl
    refine .inr ⟨_, ?_, h⟩
    unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]
    simp only [getReg_cu, e, stack_store (v := sext32To64 imm) hs hgap ha hf]; rfl
end

/-- The state after a jump. -/
def jumped (s : VmState) (pc : Nat) : VmState := { s with pc := pc, cu := s.cu - 1 }

theorem jumped_sane (h : Sane s) {pc : Nat} : Sane (jumped s pc) := ⟨h.regs, h.base, h.size, h.wr⟩

theorem goes_ja {off : Int16} (hi : prog.insns[s.pc]! = some (.ja off)) (h : P (jumped s (jumpTargetPc s.pc off))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

theorem goes_jcc64Imm {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} (hi : prog.insns[s.pc]! = some (.jcc64Imm c d off imm))
    (h : P (jumped s (if evalJcc64 c (s.getReg d) (sext32To64 imm) then jumpTargetPc s.pc off else s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

theorem goes_jcc64Reg {c : JmpCond} {d r : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.jcc64Reg c d r off))
    (h : P (jumped s (if evalJcc64 c (s.getReg d) (s.getReg r) then jumpTargetPc s.pc off else s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

theorem goes_jcc32Imm {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} (hi : prog.insns[s.pc]! = some (.jcc32Imm c d off imm))
    (h : P (jumped s (if evalJcc32 c (s.getReg d) (sext32To64 imm) then jumpTargetPc s.pc off else s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

theorem goes_jcc32Reg {c : JmpCond} {d r : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.jcc32Reg c d r off))
    (h : P (jumped s (if evalJcc32 c (s.getReg d) (s.getReg r) then jumpTargetPc s.pc off else s.pc + 1))) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; rfl, h⟩

/-- What a call saves. -/
def frameOf (s : VmState) (ret : Nat) : CallFrame := ⟨s.getReg 6, s.getReg 7, s.getReg 8, s.getReg 9, s.getReg 10, ret⟩

/-- The state behind a call. -/
def called (s : VmState) (bump : UInt64) (tgt : Nat) : VmState :=
  { s.setReg 10 (s.getReg 10 + bump) with frames := s.frames.push (frameOf s (s.pc + 1)), pc := tgt, cu := s.cu - 1 }

theorem called_sane (h : Sane s) {b : UInt64} {t : Nat} : Sane (called s b t) :=
  ⟨by have := h.regs; simpa [called, RegsWf, VmState.setReg] using this, h.base, h.size, h.wr⟩

theorem goes_call {tgt : Nat} (hi : prog.insns[s.pc]! = some (.callImm tgt)) (h : P (called s (callFrameBump prog.version prog.cfg) tgt)) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => by
    by_cases g1 : (tgt ≥ prog.numSlots || prog.insns[tgt]!.isNone) = true
    · exact .inl ⟨.invalidCallTarget, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [g1, ite_true]; rfl, by decide⟩
    by_cases g2 : s.frames.size + 1 ≥ prog.cfg.maxCallDepth
    · exact .inl ⟨.callDepthExceeded, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [ite_eq_right g1, ite_eq_left g2]; rfl, by decide⟩
    · exact .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [ite_eq_right g1, ite_eq_right g2]; rfl, h⟩

/-- The state behind a return to `f`. -/
def returned (s : VmState) (f : CallFrame) : VmState :=
  { ((((s.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9).setReg 10 f.savedR10 with
    frames := s.frames.pop, pc := f.returnPc, cu := s.cu - 1 }

theorem returned_sane (h : Sane s) {f : CallFrame} : Sane (returned s f) :=
  ⟨by have := h.regs; simpa [returned, RegsWf, VmState.setReg] using this, h.base, h.size, h.wr⟩

theorem goes_return (hi : prog.insns[s.pc]! = some .exit) (hf : 0 < s.frames.size) (h : P (returned s s.frames.back!)) : Goes prog sys s P :=
  Goes.of_step fun h1 h2 => .inr ⟨_, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_right h2, hi]; simp only [gt_iff_lt, ite_eq_left hf]; rfl, h⟩

/-- An exit from the outermost frame. -/
theorem ends_exit {n : Nat} {sF : VmState} (h : Ends prog sys n s sF) (hi : prog.insns[s.pc]! = some .exit) (hf : s.frames.size = 0) : sF = { s with cu := s.cu - 1 } := by
  unfold Ends at h
  cases n with
  | zero => simp [runFuel] at h
  | succ m =>
    rw [runFuel] at h
    unfold stepInsn at h
    split at h
    · rename_i hs
      split at hs
      · simp only [StepOutcome.halt.injEq] at hs h; rw [← hs.1] at h; cases h.1
      split at hs
      · simp only [StepOutcome.halt.injEq] at hs h; rw [← hs.1] at h; cases h.1
      rw [hi] at hs
      simp only [hf, gt_iff_lt, Nat.lt_irrefl, ite_false, StepOutcome.halt.injEq] at hs h
      rw [← h.2, ← hs.2]
    · rename_i hs
      split at hs
      · cases hs
      split at hs
      · cases hs
      rw [hi] at hs
      simp [hf] at hs

end Trjitt.Decompile.TapeCode
