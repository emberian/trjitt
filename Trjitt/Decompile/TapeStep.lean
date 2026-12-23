import Trjitt.Decompile.TapeSym

/-!
# One instruction of a tape's code

`sstep_sound`: from a state the symbolic one describes, the machine halts with an error or goes on to a state the next symbolic
one describes.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert
open Trjitt.Backend.FrameGuest (load_stack store_stack)

variable {M : Mem} {T : Nat → UInt64} {σ σ' : SSt} {s : VmState}

theorem getReg_cu (s : VmState) (c : Int64) (r : Reg) : ({ s with cu := c } : VmState).getReg r = s.getReg r := rfl

/-- What a run does next, when the machine errs or goes on to `s'`. -/
def Goes (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState) (P : VmState → Prop) : Prop :=
  (∃ c s', stepInsn prog sys s = .halt c s' ∧ c ≠ .ok) ∨ ∃ s', stepInsn prog sys s = .cont s' ∧ P s'

theorem Goes.of_step {prog : VerifiedProgram} {sys : SyscallHandler} {P : VmState → Prop} {i : Insn} (_hi : prog.insns[s.pc]! = some i)
    (h : ¬ s.cu ≤ 0 → ¬ s.pc ≥ prog.numSlots → Goes prog sys s P) : Goes prog sys s P := by
  by_cases h1 : s.cu ≤ 0
  · exact .inl ⟨_, _, by unfold stepInsn; rw [ite_eq_left h1], by decide⟩
  by_cases h2 : s.pc ≥ prog.numSlots
  · exact .inl ⟨_, _, by unfold stepInsn; rw [ite_eq_right h1, ite_eq_left h2], by decide⟩
  exact h h1 h2

/-- An instruction that computes a value for a register, or errs. -/
theorem goes_value {prog : VerifiedProgram} {sys : SyscallHandler} {i : Insn} (h : Holds M T σ s) {d : Reg} (hd : d.toNat < 10) {r : Option UInt64} {x : Sx}
    {err : VmState} {c : ExitCode} (hstep : stepInsn prog sys s = match r with
      | none => .halt c err
      | some v => .cont { s.setReg d v with pc := s.pc + i.slots, cu := s.cu - 1 })
    (hc : c ≠ .ok) (hx : ∀ v, r = some v → v = x.eval M T) :
    Goes prog sys s fun s' => Holds M T (σ.set d (some x)) s' ∧ s'.pc = s.pc + i.slots := by
  cases r with
  | none => exact .inl ⟨_, _, hstep, hc⟩
  | some v => cases hx v rfl; exact .inr ⟨_, hstep, h.setReg hd, rfl⟩

/-- **One instruction**. -/
theorem sstep_sound {prog : VerifiedProgram} {sys : SyscallHandler} (hver : prog.version = .v0) (hgap : prog.cfg.enableStackFrameGaps = false)
    (h : Holds M T σ s) {i : Insn} (hi : prog.insns[s.pc]! = some i) (hs : sstep σ i = some σ') :
    Goes prog sys s fun s' => Holds M T σ' s' ∧ s'.pc = s.pc + i.slots := by
  refine Goes.of_step hi fun h1 h2 => ?_
  have open_ : ∀ {o}, (if s.cu ≤ 0 then StepOutcome.halt .outOfCompute s else if s.pc ≥ prog.numSlots then .halt .executionOverrun { s with cu := s.cu - 1 } else o) = o :=
    fun {o} => by rw [ite_eq_right h1, ite_eq_right h2]
  cases i <;> simp only [sstep, Bool.false_eq_true, reduceCtorEq] at hs
  case alu64Imm op d imm =>
    split at hs
    · rename_i hd
      have st : stepInsn prog sys s = match evalAlu64 .v0 op true (s.getReg d) (sext32To64 imm) with
          | none => .halt .divByZeroOrOverflow { s with cu := s.cu - 1, faultKind := divFaultKind64 op (s.getReg d) (sext32To64 imm) }
          | some v => .cont { s.setReg d v with pc := s.pc + (Insn.alu64Imm op d imm).slots, cu := s.cu - 1 } := by
        unfold stepInsn; rw [open_, hi]; simp only [hver, getReg_cu]; rfl
      split at hs
      · rename_i e; subst e; cases hs
        exact goes_value (r := evalAlu64 .v0 .mov true (s.getReg d) (sext32To64 imm)) (c := .divByZeroOrOverflow)
          (err := { s with cu := s.cu - 1, faultKind := divFaultKind64 .mov (s.getReg d) (sext32To64 imm) }) h hd st (by decide) (fun v hv => by cases hv; rfl)
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, ha, rfl⟩ := hs
        exact goes_value h hd st (by decide) (fun v hv => by simp [Sx.eval, aluVal, ← h.regs d a ha, hv])
    · cases hs
  case alu64Reg op d r =>
    split at hs
    · rename_i hd
      have st : stepInsn prog sys s = match evalAlu64 .v0 op false (s.getReg d) (s.getReg r) with
          | none => .halt .divByZeroOrOverflow { s with cu := s.cu - 1, faultKind := divFaultKind64 op (s.getReg d) (s.getReg r) }
          | some v => .cont { s.setReg d v with pc := s.pc + (Insn.alu64Reg op d r).slots, cu := s.cu - 1 } := by
        unfold stepInsn; rw [open_, hi]; simp only [hver, getReg_cu]; rfl
      split at hs
      · rename_i e; subst e
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        exact goes_value (r := evalAlu64 .v0 .mov false (s.getReg d) (s.getReg r)) (c := .divByZeroOrOverflow)
          (err := { s with cu := s.cu - 1, faultKind := divFaultKind64 .mov (s.getReg d) (s.getReg r) }) h hd st (by decide) (fun v hv => by cases hv; exact h.regs r b hb)
      · split at hs
        · rename_i a b ha hb; cases hs
          exact goes_value h hd st (by decide) (fun v hv => by simp [Sx.eval, aluVal, ← h.regs d a ha, ← h.regs r b hb, hv])
        · cases hs
    · cases hs
  case alu32Reg op d r =>
    split at hs
    · rename_i hd
      have st : stepInsn prog sys s = match evalAlu32 .v0 op false (s.getReg d) (s.getReg r) with
          | none => .halt .divByZeroOrOverflow { s with cu := s.cu - 1, faultKind := divFaultKind32 op (s.getReg d) (s.getReg r) }
          | some v => .cont { s.setReg d v with pc := s.pc + (Insn.alu32Reg op d r).slots, cu := s.cu - 1 } := by
        unfold stepInsn; rw [open_, hi]; simp only [hver, getReg_cu]; rfl
      split at hs
      · rename_i e; subst e
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        exact goes_value (r := evalAlu32 .v0 .mov false (s.getReg d) (s.getReg r)) (c := .divByZeroOrOverflow)
          (err := { s with cu := s.cu - 1, faultKind := divFaultKind32 .mov (s.getReg d) (s.getReg r) }) h hd st (by decide)
          (fun v hv => by rw [h.regs r b hb] at hv; simp only [Sx.eval, aluVal, ite_true]; cases hv; rfl)
      · split at hs
        · rename_i a b ha hb; cases hs
          exact goes_value h hd st (by decide) (fun v hv => by simp [Sx.eval, aluVal, ← h.regs d a ha, ← h.regs r b hb, hv])
        · cases hs
    · cases hs
  case endian e d =>
    split at hs
    · rename_i hd
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      refine goes_value (r := some (evalEndian e (s.getReg d))) (c := .outOfCompute) (err := s) h hd ?_ (by decide) (fun v hv => by cases hv; simp only [Sx.eval, ← h.regs d a ha])
      unfold stepInsn; rw [open_, hi]; rfl
    · cases hs
  case lddw d c =>
    split at hs
    · rename_i hd; cases hs
      refine goes_value (r := some c) (c := .outOfCompute) (err := s) h hd ?_ (by decide) (fun v hv => by cases hv; rfl)
      unfold stepInsn; rw [open_, hi]; rfl
    · cases hs
  case ldx w d r off =>
    split at hs
    · rename_i hc
      obtain ⟨hd, rfl⟩ := hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨p, hp, x, hx, y, hy, rfl⟩ := hs
      obtain ⟨p1, p2, p3⟩ := place_spec h hp
      have hl := load_stack (cfg := prog.cfg) hgap p3
      refine goes_value (r := some (readRegionBytes s.mem.stack w (8 * p.1 + p.2))) (c := .outOfCompute) (err := s) h hd ?_ (by decide)
        (fun v hv => by cases hv; rw [region_input]; exact readOf_spec (h.frame _ _ hx).2 p2 hy)
      unfold stepInsn; rw [open_, hi]; simp only [getReg_cu, hl]; rfl
    · cases hs
  case stx w d r off =>
    cases w <;> simp only [reduceCtorEq] at hs
    split at hs
    · rename_i hc; subst hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨p, hp, x, hx, rfl⟩ := hs
      obtain ⟨p1, p2, p3⟩ := place_spec h hp
      have p0 : p.2 = 0 := by have : MemWidth.b8.bytes.toNat = 8 := by decide
                              omega
      rw [p0] at p3
      have hl := store_stack (cfg := prog.cfg) (x := s.getReg r) hgap h.wr p3
      refine .inr ⟨_, ?_, h.setWord p1 (h.regs r x hx) (s.pc + (Insn.stx .b8 10 r off).slots) (s.cu - 1), rfl⟩
      unfold stepInsn; rw [open_, hi]; simp only [getReg_cu, hl]; rfl
    · cases hs
  case stImm w d off imm =>
    cases w <;> simp only [reduceCtorEq] at hs
    split at hs
    · rename_i hc; subst hc
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨p1, p2, p3⟩ := place_spec h hp
      have p0 : p.2 = 0 := by have : MemWidth.b8.bytes.toNat = 8 := by decide
                              omega
      rw [p0] at p3
      have hl := store_stack (cfg := prog.cfg) (x := sext32To64 imm) hgap h.wr p3
      refine .inr ⟨_, ?_, h.setWord p1 (x := .lit (sext32To64 imm)) rfl (s.pc + (Insn.stImm .b8 10 off imm).slots) (s.cu - 1), rfl⟩
      unfold stepInsn; rw [open_, hi]; simp only [getReg_cu, hl]; rfl
    · cases hs

#trjitt_verify_axioms sstep_sound

end Trjitt.Decompile.TapeCode
