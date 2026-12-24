-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCode
import Trjitt.Decompile.TapeCalleeSound
import Trjitt.Decompile.TapeDagSound

/-!
# The code of paths, followed symbolically

`Holds` ties a symbolic state (`SSt`) to the machine: registers, the words of the frame, words above it, and memory outside of the stack
as it was at the start. `sstep_sound` follows one instruction.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

def Sx.eval (M : Mem) (T : Nat → UInt64) : Sx → UInt64
  | .v k => T k
  | .lit c => c
  | .mem w a => readM M a w
  | .alu w32 imm op a b => aluVal w32 imm op (a.eval M T) (b.eval M T)
  | .endian e a => evalEndian e (a.eval M T)

/-- Where the code's frame is, the memory it was started on, and the frames below. -/
structure Ground where
  base : Nat
  m0 : GuestMem
  fr : Array CallFrame

def Ground.fp (G : Ground) : UInt64 := 0x200000000 + (G.base + 4096).toUInt64

structure Holds (G : Ground) (M : Mem) (T : Nat → UInt64) (σ : SSt) (s : VmState) : Prop where
  sane   : Sane s
  room   : G.base + 8192 ≤ stackLen
  sregs  : σ.regs.size = 10
  regs   : ∀ r x, σ.reg r = some x → s.getReg r = x.eval M T
  r10    : s.getReg 10 = G.fp
  frames : s.frames = G.fr
  frame  : ∀ j x, σ.word j = some x → j < 512 ∧ readM (stk s) (G.base + 8 * j) .b8 = x.eval M T
  cells  : ∀ e ∈ σ.cells, G.base + 4096 ≤ e.1 ∧ e.1 + e.2.1.bytes.toNat ≤ stackLen ∧ readM (stk s) e.1 e.2.1 = e.2.2.eval M T
  rest   : { s.mem with stack := G.m0.stack } = G.m0

section
variable {G : Ground} {M : Mem} {T : Nat → UInt64} {σ σ' : SSt} {s : VmState}

theorem nat_word {n : Nat} (h : n < 0x300000000) : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)

theorem fp_nat (h : G.base + 8192 ≤ stackLen) : G.fp.toNat = stackAt + G.base + 4096 := by
  unfold stackLen at h
  have e : (0x200000000 : UInt64).toNat = 0x200000000 := by decide
  unfold Ground.fp
  rw [UInt64.toNat_add, nat_word (by omega), e, stackAt_eq]
  omega

theorem sreg_set (h : σ.regs.size = 10) {d r : Reg} (hd : d.toNat < 10) (x : Option Sx) : (σ.set d x).reg r = if r = d then x else σ.reg r := by
  unfold SSt.reg SSt.set
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : r = d
  · subst e; simp [h, hd]
  · rw [ite_eq_right (c := d.toNat = r.toNat) (fun h => e (UInt8.toNat_inj.mp h.symm)), ite_eq_right e]

theorem word_set {j i : Nat} {x : Option Sx} {y : Sx} (h : (σ.setWord j x).word i = some y) : (i = j ∧ x = some y) ∨ (i ≠ j ∧ σ.word i = some y) := by
  unfold SSt.word SSt.setWord at h
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h
  by_cases e : j = i
  · subst e
    simp only [ite_true] at h
    split at h
    · exact .inl ⟨rfl, by simpa using h⟩
    · simp at h
  · rw [ite_eq_right e] at h
    exact .inr ⟨fun h => e h.symm, by simpa [SSt.word, Array.getD_eq_getD_getElem?] using h⟩

/-- Something else is known of a register, and the machine did not move. -/
theorem Holds.rename (h : Holds G M T σ s) {r : Reg} (hr : r.toNat < 10) {x : Option Sx} (hx : ∀ y, x = some y → s.getReg r = y.eval M T) : Holds G M T (σ.set r x) s where
  sane := h.sane
  room := h.room
  sregs := by simp [SSt.set, h.sregs]
  regs := fun q y hy => by
    rw [sreg_set h.sregs hr] at hy
    split at hy
    · rename_i e; subst e; exact hx y hy
    · exact h.regs q y hy
  r10 := h.r10
  frames := h.frames
  frame := h.frame
  cells := h.cells
  rest := h.rest

theorem reg_lt {r : Reg} {x : Sx} (h : σ.reg r = some x) : r.toNat < 10 := by
  unfold SSt.reg at h; split at h
  · assumption
  · cases h

/-- A register written. -/
theorem Holds.put (h : Holds G M T σ s) {d : Reg} (hd : d.toNat < 10) {x : Sx} {v : UInt64} (hv : v = x.eval M T) {pc : Nat} : Holds G M T (σ.set d (some x)) (wrote s d v pc) := by
  have h1 : Holds G M T (σ.set d none) (wrote s d v pc) :=
    { sane := wrote_sane h.sane, room := h.room, sregs := by simp [SSt.set, h.sregs]
      regs := fun q y hy => by
        rw [sreg_set h.sregs hd] at hy
        split at hy
        · cases hy
        · rename_i e; rw [wrote_ne e]; exact h.regs q y hy
      r10 := by rw [wrote_ne (ten_ne hd)]; exact h.r10
      frames := h.frames, frame := h.frame, cells := h.cells, rest := h.rest }
  have h2 := h1.rename hd (x := some x) fun y hy => by cases hy; rw [wrote_self h.sane (by omega)]; exact hv
  have e : (σ.set d none).set d (some x) = σ.set d (some x) := by unfold SSt.set; simp
  rwa [e] at h2

theorem Holds.jump (h : Holds G M T σ s) (pc : Nat) : Holds G M T σ (jumped s pc) :=
  ⟨jumped_sane h.sane, h.room, h.sregs, h.regs, h.r10, h.frames, h.frame, h.cells, h.rest⟩

theorem place_spec {w : MemWidth} {off : Int16} {p : Nat × Nat} (h : Holds G M T σ s) (hp : placeOf w off = some p) :
    p.1 < 512 ∧ p.2 + w.bytes.toNat ≤ 8 ∧ (s.getReg 10 + offU off).toNat = stackAt + (G.base + (8 * p.1 + p.2)) := by
  unfold placeOf at hp
  dsimp only at hp
  split at hp
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    cases hp
    have hw := width_pos w
    refine ⟨by dsimp only; omega, h3, ?_⟩
    have := h.room
    unfold stackLen at this
    have e := add_off (x := s.getReg 10) (off := off) (n := stackAt + G.base + 4096) (by rw [h.r10]; exact fp_nat h.room) (by rw [stackAt_eq]; omega) (by rw [stackAt_eq]; omega)
    rw [e]; dsimp only; omega
  · cases hp

/-- A read inside a word that is a copy of memory. -/
theorem readOf_spec {S : Mem} {o : Nat} {x y : Sx} {w : MemWidth} {i : Nat} (hx : readM S o .b8 = x.eval M T) (hi : i + w.bytes.toNat ≤ 8)
    (hy : readOf x w i = some y) : readM S (o + i) w = y.eval M T := by
  have narrow : ∀ a, x = .mem .b8 a → readM S (o + i) w = readM M (a + i) w := by
    intro a e
    subst e
    refine WordIs.eq (WordIs.trans_bytes (readM_is S (o + i) w) (c := fun q => M (a + i + q)) fun q hq => ?_) (readM_is M (a + i) w)
    have h1 := readM_is S o .b8 (i + q) (by omega)
    have h2 := readM_is M a .b8 (i + q) (by omega)
    have hx' : readM S o .b8 = readM M a .b8 := hx
    have b8 : i + q < MemWidth.b8.bytes.toNat := by rw [bytes_b8]; omega
    rw [ite_eq_left b8] at h1 h2
    rw [hx', h2] at h1
    dsimp only at h1 ⊢
    rw [Nat.add_assoc a, Nat.add_assoc o, h1]
  unfold readOf at hy
  split at hy
  · cases hy; exact hx
  · cases hy; exact narrow _ rfl
  · cases hy

theorem above_spec {d : Reg} {off : Int16} {w : MemWidth} {o : Nat} (h : Holds G M T σ s) (ho : σ.above G.base d off w = some o) :
    (s.getReg d + offU off).toNat = stackAt + o ∧ G.base + 4096 ≤ o ∧ o + w.bytes.toNat ≤ stackLen := by
  unfold SSt.above at ho
  rw [Option.bind_eq_some_iff] at ho
  obtain ⟨b, hb, ho⟩ := ho
  dsimp only at ho
  have e : s.getReg d = b := by
    split at hb
    · rename_i e; subst e; exact h.r10.trans (Option.some.inj hb)
    · split at hb
      · rename_i c hc; exact (h.regs _ _ hc).trans (Option.some.inj hb)
      · cases hb
  rw [e]
  split at ho
  · rename_i hc
    have ho := Option.some.inj ho
    omega
  · cases ho

theorem frame_apart {S : Mem} {base j o : Nat} {w : MemWidth} {v : UInt64} (hj : j < 512) (h : base + 4096 ≤ o) : readM (writeM S o w v) (base + 8 * j) .b8 = readM S (base + 8 * j) .b8 :=
  readM_off (.inl (by rw [bytes_b8]; omega))

theorem word_apart {S : Mem} {base i j : Nat} {v : UInt64} (h : i ≠ j) : readM (writeM S (base + 8 * j) .b8 v) (base + 8 * i) .b8 = readM S (base + 8 * i) .b8 :=
  readM_off (by rw [bytes_b8]; omega)

theorem cell_apart {S : Mem} {base j o : Nat} {w : MemWidth} {v : UInt64} (hj : j < 512) (h : base + 4096 ≤ o) : readM (writeM S (base + 8 * j) .b8 v) o w = readM S o w :=
  readM_off (.inr (by rw [bytes_b8]; omega))

/-- Memory changed by a store to the stack. -/
theorem Holds.stored (h : Holds G M T σ s) {τ : SSt} (hr : τ.regs = σ.regs) {o : Nat} {w : MemWidth} {v : UInt64} {pc : Nat} (hf : o + w.bytes.toNat ≤ stackLen)
    (h1 : ∀ j x, τ.word j = some x → j < 512 ∧ readM (writeM (stk s) o w v) (G.base + 8 * j) .b8 = x.eval M T)
    (h2 : ∀ e ∈ τ.cells, G.base + 4096 ≤ e.1 ∧ e.1 + e.2.1.bytes.toNat ≤ stackLen ∧ readM (writeM (stk s) o w v) e.1 e.2.1 = e.2.2.eval M T) :
    Holds G M T τ (TapeCode.stored s o w v pc) := by
  have k := stored_stk (pc := pc) (v := v) h.sane hf
  exact { sane := stored_sane h.sane, room := h.room, sregs := by rw [hr]; exact h.sregs
          regs := fun r x hx => h.regs r x (by unfold SSt.reg at hx ⊢; rw [← hr]; exact hx)
          r10 := h.r10, frames := h.frames, frame := by rw [k]; exact h1, cells := by rw [k]; exact h2, rest := h.rest }

/-- A word of the frame written. -/
theorem Holds.setWord (h : Holds G M T σ s) {j : Nat} (hj : j < 512) {x : Sx} {v : UInt64} (hv : v = x.eval M T) {pc : Nat} :
    Holds G M T (σ.setWord j (some x)) (TapeCode.stored s (G.base + 8 * j) .b8 v pc) := by
  refine h.stored (τ := σ.setWord j (some x)) (by unfold SSt.setWord; rfl) (by have := h.room; rw [bytes_b8]; omega) (fun i y hy => ?_) fun e he => ?_
  · rcases word_set hy with ⟨rfl, e⟩ | ⟨hne, hy⟩
    · cases e; exact ⟨hj, by rw [readM_self, trunc_b8, hv]⟩
    · obtain ⟨h1, h2⟩ := h.frame i y hy
      exact ⟨h1, (word_apart hne).trans h2⟩
  · obtain ⟨h1, h2, h3⟩ := h.cells e he
    exact ⟨h1, h2, (cell_apart hj h1).trans h3⟩

/-- A word above the frame written. -/
theorem Holds.setCell (h : Holds G M T σ s) {o : Nat} (ho : G.base + 4096 ≤ o) (hf : o + 8 ≤ stackLen) {x : Sx} {v : UInt64} (hv : v = x.eval M T) {pc : Nat} :
    Holds G M T { σ with cells := (o, .b8, x) :: σ.cells.filter fun e => decide (e.1 + e.2.1.bytes.toNat ≤ o ∨ o + 8 ≤ e.1) } (TapeCode.stored s o .b8 v pc) := by
  have fit : o + MemWidth.b8.bytes.toNat ≤ stackLen := by rw [bytes_b8]; exact hf
  refine h.stored (τ := { σ with cells := (o, .b8, x) :: σ.cells.filter fun e => decide (e.1 + e.2.1.bytes.toNat ≤ o ∨ o + 8 ≤ e.1) }) rfl fit (fun i y hy => ?_) fun e he => ?_
  · obtain ⟨h1, h2⟩ := h.frame i y hy
    exact ⟨h1, (frame_apart h1 ho).trans h2⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ho, fit, by rw [readM_self, trunc_b8, hv]⟩
    · rw [List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨h1, h2, h3⟩ := h.cells e he.1
      exact ⟨h1, h2, (readM_off (by rw [bytes_b8]; exact he.2)).trans h3⟩

/-- **One instruction.** -/
theorem sstep_sound {Q : VerifiedProgram} {sys : SyscallHandler} (hver : Q.version = .v0) (hgap : Q.cfg.enableStackFrameGaps = false)
    (h : Holds G M T σ s) {i : Insn} (hi : Q.insns[s.pc]! = some i) (hs : sstep G.base σ i = some σ') :
    Goes Q sys s fun s' => Holds G M T σ' s' ∧ s'.pc = s.pc + i.slots := by
  cases i <;> simp only [sstep, reduceCtorEq] at hs
  case alu64Imm op d imm =>
    split at hs
    · rename_i hd
      refine goes_alu64Imm hver hi fun v hv => ⟨?_, rfl⟩
      split at hs
      · rename_i e; subst e; cases hs; cases hv; exact h.put hd rfl
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨a, ha, rfl⟩ := hs
        exact h.put hd (by simp [Sx.eval, aluVal, ← h.regs d a ha, hv])
    · cases hs
  case alu64Reg op d r =>
    split at hs
    · rename_i hd
      refine goes_alu64Reg hver hi fun v hv => ⟨?_, rfl⟩
      split at hs
      · rename_i e; subst e
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        cases hv; exact h.put hd (h.regs r b hb)
      · split at hs
        · rename_i a b ha hb; cases hs
          exact h.put hd (by simp [Sx.eval, aluVal, ← h.regs d a ha, ← h.regs r b hb, hv])
        · cases hs
    · cases hs
  case alu32Reg op d r =>
    split at hs
    · rename_i hd
      refine goes_alu32Reg hver hi fun v hv => ⟨?_, rfl⟩
      split at hs
      · rename_i e; subst e
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        rw [h.regs r b hb] at hv
        exact h.put hd (by simp only [Sx.eval, aluVal, ite_true]; cases hv; rfl)
      · split at hs
        · rename_i a b ha hb; cases hs
          exact h.put hd (by simp [Sx.eval, aluVal, ← h.regs d a ha, ← h.regs r b hb, hv])
        · cases hs
    · cases hs
  case endian e d =>
    split at hs
    · rename_i hd
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      exact goes_endian hi ⟨h.put hd (by simp only [Sx.eval, ← h.regs d a ha]), rfl⟩
    · cases hs
  case lddw d c =>
    split at hs
    · rename_i hd; cases hs; exact goes_lddw hi ⟨h.put hd rfl, rfl⟩
    · cases hs
  case ldx w d r off =>
    split at hs
    · rename_i hd
      split at hs
      · rename_i p hp
        split at hp
        · rename_i e; subst e
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
          obtain ⟨x, hx, y, hy, rfl⟩ := hs
          obtain ⟨p1, p2, p3⟩ := place_spec h hp
          have hr := h.room
          refine goes_ldx_stack hgap hi h.sane p3 (by omega) ⟨h.put hd ?_, rfl⟩
          rw [← Nat.add_assoc]
          exact readOf_spec (h.frame _ _ hx).2 p2 hy
        · cases hp
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
        obtain ⟨o, ho, e, he, rfl⟩ := hs
        obtain ⟨g1, g2, g3⟩ := above_spec h ho
        have hm := h.cells e (List.mem_of_find?_eq_some he)
        have hf := List.find?_some he
        rw [decide_eq_true_eq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact goes_ldx_stack hgap hi h.sane g1 g3 ⟨h.put hd hm.2.2, rfl⟩
    · cases hs
  case stx w d r off =>
    cases w <;> simp only [reduceCtorEq] at hs
    rw [Option.bind_eq_some_iff] at hs
    obtain ⟨x, hx, hs⟩ := hs
    split at hs
    · rename_i p hp
      split at hp
      · rename_i e; subst e; cases hs
        obtain ⟨p1, p2, p3⟩ := place_spec h hp
        have p0 : p.2 = 0 := by rw [bytes_b8] at p2; omega
        rw [p0, Nat.add_zero] at p3
        have hr := h.room
        exact goes_stx hgap hi h.sane p3 (by rw [bytes_b8]; omega) ⟨h.setWord p1 (h.regs r x hx), rfl⟩
      · cases hp
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨o, ho, rfl⟩ := hs
      obtain ⟨g1, g2, g3⟩ := above_spec h ho
      exact goes_stx hgap hi h.sane g1 g3 ⟨h.setCell g2 (by rw [bytes_b8] at g3; exact g3) (h.regs r x hx), rfl⟩
  case stImm w d off imm =>
    cases w <;> simp only [reduceCtorEq] at hs
    split at hs
    · rename_i e; subst e
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨p1, p2, p3⟩ := place_spec h hp
      have p0 : p.2 = 0 := by rw [bytes_b8] at p2; omega
      rw [p0, Nat.add_zero] at p3
      have hr := h.room
      exact goes_stImm hgap hi h.sane p3 (by rw [bytes_b8]; omega) ⟨h.setWord p1 (x := .lit (sext32To64 imm)) rfl, rfl⟩
    · cases hs

#trjitt_verify_axioms sstep_sound

end
end Trjitt.Decompile.TapeCode
