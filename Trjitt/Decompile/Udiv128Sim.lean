-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Cost
import Trjitt.Decompile.MemFrame
import Trjitt.Ir.PassBase

/-!
# Symbolic states stand for machine states

The certifier's claims are about more than one machine: the reference semantics (`Udiv128Vm.lean`), and the re-run of a
recorded call by itself, which is what a tape means by it (`Udiv128Replay.lean`). `World` is what the proof needs of a machine.

`CertIn W f s`: called with its arguments, the function at `f` returns what `s` says, after exactly `s.steps`
instructions and at most `s.bound`, and changes no byte but its output and its own frames. `Rel` relates a symbolic state
to a machine's inside such a call.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

/-! ## Machines -/

def bump (p : VerifiedProgram) : UInt64 := callFrameBump p.version p.cfg

/-- The registers a return gives back. -/
def back (R1 R : Regs) : Regs := { R1 with r6 := R.r6, r7 := R.r7, r8 := R.r8, r9 := R.r9, r10 := R.r10 }

/-- A machine that runs the program `p`. `S`: what a run inside one call does not change. `Go s pc R m n pc' R' m'`: from `pc` with
registers `R` and memory `m`, `n` instructions lead to `pc'`, `R'` and `m'`. -/
structure World (p : VerifiedProgram) where
  S : Type
  Mem : Type
  load : Mem → MemWidth → UInt64 → Option UInt64
  /-- Of eight bytes. -/
  store : Mem → UInt64 → UInt64 → Option Mem
  /-- Eight bytes at the address can be stored. -/
  ok : Mem → UInt64 → Prop
  /-- They can, and they are stack. -/
  own : Mem → UInt64 → Prop
  /-- So many more calls can be made, one inside the other. -/
  room : S → Nat → Prop
  /-- Inside a call made at a PC. -/
  push : S → Regs → Nat → S
  Go : S → Nat → Regs → Mem → Nat → Nat → Regs → Mem → Prop
  /-- The next instruction stops the program with a division by zero. -/
  Trap : S → Nat → Regs → Mem → Prop
  own_ok : ∀ {m a}, own m a → ok m a
  store_some : ∀ {m a} v, ok m a → ∃ m', store m a v = some m'
  keep_ok : ∀ {m a v m' b}, ok m a → store m a v = some m' → ok m b → ok m' b
  keep_own : ∀ {m a v m' b}, ok m a → store m a v = some m' → own m b → own m' b
  self : ∀ {m a v m'}, ok m a → store m a v = some m' → load m' .b8 a = some v
  far : ∀ {m a v m' w b}, ok m a → store m a v = some m' → Apart a 8 b w.bytes.toNat → load m' w b = load m w b
  low : ∀ {m a v}, own m a → load m .b8 a = some v → load m .b4 a = some (v &&& 0xFFFFFFFF)
  room_le : ∀ {s d d'}, room s d → d' ≤ d → room s d'
  room_push : ∀ {s d R pc}, room s (d + 1) → room (push s R pc) d
  refl : ∀ {s pc R m}, Go s pc R m 0 pc R m
  trans : ∀ {s pc R m n pc1 R1 m1 n' pc2 R2 m2}, Go s pc R m n pc1 R1 m1 → Go s pc1 R1 m1 n' pc2 R2 m2 → Go s pc R m (n + n') pc2 R2 m2
  aluI : ∀ {s pc R m op} {d : Reg} {imm v}, Fetch p pc (.alu64Imm op d imm) → evalAlu64 p.version op true (R.get d.toNat) (sext32To64 imm) = some v →
    Go s pc R m 1 (pc + 1) (R.set d.toNat v) m
  aluR : ∀ {s pc R m op} {d r : Reg} {v}, Fetch p pc (.alu64Reg op d r) → evalAlu64 p.version op false (R.get d.toNat) (R.get r.toNat) = some v →
    Go s pc R m 1 (pc + 1) (R.set d.toNat v) m
  trap : ∀ {s pc R m op} {d r : Reg}, Fetch p pc (.alu64Reg op d r) → op = .div ∨ op = .mod → R.get r.toNat = 0 → Trap s pc R m
  lddw : ∀ {s pc R m} {d : Reg} {v}, Fetch p pc (.lddw d v) → Go s pc R m 1 (pc + 2) (R.set d.toNat v) m
  ldx : ∀ {s pc R m w} {d r : Reg} {off v}, Fetch p pc (.ldx w d r off) → load m w (ea (R.get r.toNat) off) = some v →
    Go s pc R m 1 (pc + 1) (R.set d.toNat v) m
  stx : ∀ {s pc R m} {d r : Reg} {off m'}, Fetch p pc (.stx .b8 d r off) → store m (ea (R.get d.toNat) off) (R.get r.toNat) = some m' →
    Go s pc R m 1 (pc + 1) R m'
  ja : ∀ {s pc R m off}, Fetch p pc (.ja off) → Go s pc R m 1 (jumpTargetPc pc off) R m
  /-- A branch that is taken past a division by what it found to be zero is out of bounds (`skips`). -/
  jccI : ∀ {s pc R m c} {d : Reg} {off imm}, Fetch p pc (.jcc64Imm c d off imm) → (evalJcc64 c (R.get d.toNat) (sext32To64 imm) = true → skips p pc = false) →
    Go s pc R m 1 (if evalJcc64 c (R.get d.toNat) (sext32To64 imm) then jumpTargetPc pc off else pc + 1) R m
  jccR : ∀ {s pc R m c} {d r : Reg} {off}, Fetch p pc (.jcc64Reg c d r off) →
    Go s pc R m 1 (if evalJcc64 c (R.get d.toNat) (R.get r.toNat) then jumpTargetPc pc off else pc + 1) R m
  call : ∀ {s pc R m f n pc1 R1 m1}, Fetch p pc (.callImm f) → f < p.numSlots → p.insns[f]!.isSome → room s 1 → Fetch p pc1 .exit →
    Go (push s R pc) f (R.set 10 (R.get 10 + bump p)) m n pc1 R1 m1 → Go s pc R m (n + 2) (pc + 1) (back R1 R) m1

variable {p : VerifiedProgram} {W : World p}

/-! ## The contract of a function -/

/-- `n` bytes from `b` on do not touch the function's `d + 1` frames. -/
def OffFrames (p : VerifiedProgram) (d : Nat) (sp : UInt64) (b : UInt64) (n : Nat) : Prop :=
  b.toNat + n ≤ sp.toNat - 4096 ∨ sp.toNat + d * (bump p).toNat ≤ b.toNat

/-- At entry: `d` more frames fit below, `len` bytes at `ret` take the output and lie outside the frames. -/
structure Pre (W : World p) (d len : Nat) (s : W.S) (sp ret : UInt64) (m : W.Mem) : Prop where
  low : 4096 ≤ sp.toNat
  high : sp.toNat + d * (bump p).toNat < 2 ^ 64
  frames : ∀ i, i ≤ d → ∀ o, o + 8 ≤ 4096 → W.own m (sp + UInt64.ofNat (i * (bump p).toNat) - 4096 + UInt64.ofNat o)
  room : W.room s d
  fits : ret.toNat + len ≤ 2 ^ 64 ∨ len = 0
  out : ∀ o, o + 8 ≤ len → o % 8 = 0 → W.ok m (ret + UInt64.ofNat o)
  apart : len = 0 ∨ OffFrames p d sp ret len

/-- `b` and `n` bytes on are outside what the function may write. -/
def Kept (p : VerifiedProgram) (d len : Nat) (sp ret : UInt64) (b : UInt64) (n : Nat) : Prop :=
  (len = 0 ∨ Apart b n ret len) ∧ OffFrames p d sp b n

/-- What stays as it was. -/
structure Frame (W : World p) (d len : Nat) (sp ret : UInt64) (m0 m : W.Mem) : Prop where
  loads : ∀ w b, Kept p d len sp ret b w.bytes.toNat → W.load m w b = W.load m0 w b
  ok : ∀ b, W.ok m0 b → W.ok m b
  own : ∀ b, W.own m0 b → W.own m b

def Spec.len (s : Spec) : Nat := if s.regs then 0 else s.kind.outLen

/-- Argument `i` of a call. -/
def Spec.arg (s : Spec) (R : Regs) (i : Nat) : UInt64 := R.get ((if s.regs then 1 else 2) + i)

/-- The words a function returns. -/
def Kind.words : Kind → UInt64 → UInt64 → UInt64 → UInt64 → List UInt64
  | .mul, a, b, c, d => [lowW (nat2 a b * nat2 c d), highW (nat2 a b * nat2 c d)]
  | .shl, a, b, c, _ => [Fn.shlLo.eval a c 0 0, Fn.shlHi.eval a b c 0]
  | .shr, a, b, c, _ => [Fn.shrLo.eval a b c 0, Fn.shrHi.eval b c 0 0]
  | .divmod, a, b, c, d =>
    [lowW (nat2 a b / nat2 c d), highW (nat2 a b / nat2 c d), lowW (nat2 a b % nat2 c d), highW (nat2 a b % nat2 c d)]
  | .div, a, b, c, d => [lowW (nat2 a b / nat2 c d), highW (nat2 a b / nat2 c d)]
  | .rem, a, b, c, d => [lowW (nat2 a b % nat2 c d), highW (nat2 a b % nat2 c d)]

def Spec.words (s : Spec) (R : Regs) : List UInt64 := s.kind.words (s.arg R 0) (s.arg R 1) (s.arg R 2) (s.arg R 3)

/-- **The instructions a call takes, its return included.** They depend on the operands alone. -/
def Spec.steps (s : Spec) (R : Regs) : Nat := s.cost.steps (operands (s.arg R 0) (s.arg R 1) (s.arg R 2) (s.arg R 3))

/-- The divisor, where there is one, is not zero. -/
def Spec.ok (s : Spec) (R : Regs) : Prop := s.kind.divides = true → nat2 (s.arg R 2) (s.arg R 3) ≠ 0

/-- At its return the function has the words `w` where they belong. -/
structure Post (W : World p) (s : Spec) (w : List UInt64) (R : Regs) (m : W.Mem) (R' : Regs) (m' : W.Mem) : Prop where
  frame : Frame W s.depth s.len (R.get 10) (R.get 1) m m'
  inRegs : s.regs = true → w = [R'.get 0, R'.get 1]
  inMem : s.regs = false → ∀ i x, w[i]? = some x → W.load m' .b8 (R.get 1 + UInt64.ofNat (8 * i)) = some x

/-- **What a certificate says of a function**, for every state at its entry: it comes to a return. -/
def CertIn (W : World p) (f : Nat) (s : Spec) : Prop :=
  ∀ st R m, Pre W s.depth s.len st (R.get 10) (R.get 1) m → s.ok R →
    ∃ n pc' R' m', n + 1 = s.steps R ∧ n + 1 ≤ s.bound ∧ W.Go st f R m n pc' R' m' ∧ Fetch p pc' .exit ∧ Post W s (s.words R) R m R' m'

/-! ## The relation -/

/-- What one run is about: the function's frames below its own, its output bytes, and the machine at its entry: frame
pointer, address of the output, memory. -/
structure Ctx (W : World p) where
  d : Nat
  len : Nat
  s0 : W.S
  sp : UInt64
  ret : UInt64
  m0 : W.Mem

/-- The address of a cell. -/
def Ctx.addr (C : Ctx W) (c : Bool × Nat) : UInt64 :=
  if c.1 then C.ret + UInt64.ofNat c.2 else C.sp - 4096 + UInt64.ofNat c.2

def Ctx.legal (C : Ctx W) (c : Bool × Nat) : Prop := if c.1 then c.2 + 8 ≤ C.len ∧ c.2 % 8 = 0 else c.2 + 8 ≤ 4096

abbrev Ctx.Pre (C : Ctx W) : Prop := Udiv128.Pre W C.d C.len C.s0 C.sp C.ret C.m0
abbrev Ctx.Frame (C : Ctx W) (m : W.Mem) : Prop := Udiv128.Frame W C.d C.len C.sp C.ret C.m0 m

structure Rel (C : Ctx W) (ρ : Nat → UInt64) (σ : Sy) (R : Regs) (m : W.Mem) : Prop where
  len : σ.regs.length = 11
  regs : ∀ i t, σ.reg i = some t → R.get i = t.den ρ
  cells : ∀ x ∈ σ.cells, C.legal x.1 ∧ W.load m .b8 (C.addr x.1) = some (x.2.den ρ)
  frame : C.Frame m

/-- The variables for the frame pointer and the address of the output. -/
structure Base (C : Ctx W) (ρ : Nat → UInt64) : Prop where
  sp : ρ 0 = C.sp
  ret : C.len ≠ 0 → ρ 1 = C.ret

variable {C : Ctx W} {ρ : Nat → UInt64}

theorem Rel.pc {σ : Sy} {R : Regs} {m : W.Mem} (h : Rel C ρ σ R m) (pc : Nat) : Rel C ρ { σ with pc } R m :=
  ⟨h.len, h.regs, h.cells, h.frame⟩

theorem set_reg {σ : Sy} (hl : σ.regs.length = 11) (r : Nat) (t : Option T) (i : Nat) :
    (σ.set r t).reg i = if r = i ∧ r < 11 then t else σ.reg i := by
  simp only [Sy.reg, Sy.set, List.getElem?_set, hl]
  by_cases h : r = i
  · subst h
    by_cases hr : r < 11
    · simp [hr]
    · simp [hr, hl]
  · simp [h]

theorem Regs.get_set (R : Regs) (r i : Nat) (v : UInt64) : (R.set r v).get i = if r = i ∧ r < 11 then v else R.get i := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | n + 11 => rw [ite_eq_right (by omega)]; rfl
  | n + 11 => rw [ite_eq_right (by omega)]; rfl

theorem Rel.set {σ : Sy} {R : Regs} {m : W.Mem} (h : Rel C ρ σ R m) (r : Nat) {t : Option T} {v : UInt64}
    (hv : ∀ u, t = some u → v = u.den ρ) (pc : Nat) : Rel C ρ { σ.set r t with pc } (R.set r v) m := by
  refine ⟨by simp [Sy.set, h.len], fun i u hu => ?_, h.cells, h.frame⟩
  have hu' : (σ.set r t).reg i = some u := hu
  rw [set_reg h.len] at hu'
  rw [Regs.get_set]
  split at hu' <;> rename_i hc
  · rw [ite_eq_left hc]; exact hv u hu'
  · rw [ite_eq_right hc]; exact h.regs i u hu'

theorem cell_mem {σ : Sy} {c : Bool × Nat} {t : T} (h : σ.cell c = some t) : (c, t) ∈ σ.cells := by
  unfold Sy.cell at h
  cases hf : σ.cells.find? fun x => decide (x.1 = c) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h; cases h
    have h1 := List.find?_some hf
    simp only [decide_eq_true_eq] at h1
    subst h1
    exact List.mem_of_find?_eq_some hf

/-- An address term of a cell is the cell's address, and `n` bytes fit there. -/
theorem place_sound (hB : Base C ρ) {len n : Nat} {t : T} {c : Bool × Nat} (hn : 0 < n) (hl : len = 0 ∨ len ≤ C.len)
    (h : place len n t = some c) : t.den ρ = C.addr c ∧ if c.1 then c.2 + n ≤ len ∧ c.2 % 8 = 0 else c.2 + n ≤ 4096 := by
  have own : ∀ z : UInt64, z + ρ 0 = C.sp - 4096 + UInt64.ofNat (z + 4096).toNat := by
    intro z; rw [UInt64.ofNat_toNat, hB.sp]; grind
  unfold place at h
  dsimp only at h
  split at h
  · simp only [↓reduceIte] at h
    split at h
    · rename_i hc; cases h
      have : C.len ≠ 0 := by simp at hc; omega
      refine ⟨?_, hc⟩
      simp only [Ctx.addr, ↓reduceIte, T.den, hB.ret this]
      simp
    · cases h
  · split at h
    · rename_i c' z hc; subst hc
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hc; cases h
        refine ⟨?_, hc⟩
        simp only [Ctx.addr, Bool.false_eq_true, ↓reduceIte, T.den]
        rw [← own]; grind
      · cases h
    · cases h
  · split at h
    · rename_i c' z hc; subst hc
      simp only [↓reduceIte] at h
      split at h
      · rename_i hc; cases h
        have : C.len ≠ 0 := by omega
        refine ⟨?_, hc⟩
        simp only [Ctx.addr, ↓reduceIte, T.den, hB.ret this, UInt64.ofNat_toNat]
        grind
      · cases h
    · cases h
  · cases h

/-! ### Cells of the frame and of the output -/

theorem own_toNat (hp : C.Pre) {o : Nat} (h : o ≤ 4096) :
    (C.addr (false, o)).toNat = (C.sp).toNat - 4096 + o := by
  have := hp.low
  have := (C.sp).toNat_lt
  simp only [Ctx.addr, Bool.false_eq_true, ↓reduceIte]
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hp.low),
    UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega), show (4096 : UInt64).toNat = 4096 from rfl]
  omega

theorem ret_toNat (hp : C.Pre) {o : Nat} (h : o < C.len) :
    (C.addr (true, o)).toNat = (C.ret).toNat + o := by
  have := hp.fits
  simp only [Ctx.addr, ↓reduceIte]
  have hl := (C.ret).toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega)]
  omega

/-- Cells that do not overlap have addresses apart. -/
theorem cells_apart (hp : C.Pre) {c x : Bool × Nat} {n : Nat} (hn : 0 < n)
    (hc : if c.1 then c.2 + n ≤ C.len else c.2 + n ≤ 4096) (hx : C.legal x)
    (h : (x.1 != c.1 || decide (x.2 + 8 ≤ c.2) || decide (c.2 + n ≤ x.2)) = true) :
    Apart (C.addr c) n (C.addr x) 8 := by
  obtain ⟨cb, co⟩ := c
  obtain ⟨xb, xo⟩ := x
  have hlow := hp.low
  unfold Ctx.legal at hx
  unfold Apart
  cases cb <;> cases xb <;>
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hc hx h
  · rw [own_toNat hp (by omega), own_toNat hp (by omega)]; omega
  · rw [own_toNat hp (by omega), ret_toNat hp (by omega)]
    have := hp.apart
    unfold OffFrames at this
    omega
  · rw [ret_toNat hp (by omega), own_toNat hp (by omega)]
    have := hp.apart
    unfold OffFrames at this
    omega
  · rw [ret_toNat hp (by omega), ret_toNat hp (by omega)]; omega

theorem addr_writable (hp : C.Pre) {c : Bool × Nat} (hc : C.legal c) :
    W.ok C.m0 (C.addr c) := by
  obtain ⟨cb, co⟩ := c
  unfold Ctx.legal at hc
  cases cb
  · have hf := hp.frames 0 (Nat.zero_le _)
    simp only [Nat.zero_mul, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hf
    exact W.own_ok (hf co (by simpa using hc))
  · have hc : co + 8 ≤ C.len ∧ co % 8 = 0 := by simpa using hc
    exact hp.out co hc.1 hc.2

/-- What a store to a cell keeps. -/
theorem kept_apart (hp : C.Pre) {c : Bool × Nat} (hc : C.legal c) {b : UInt64} {n : Nat}
    (hk : Kept p C.d C.len C.sp C.ret b n) : Apart (C.addr c) 8 b n := by
  obtain ⟨cb, co⟩ := c
  obtain ⟨h1, h2⟩ := hk
  have hlow := hp.low
  unfold Ctx.legal at hc
  unfold OffFrames at h2
  unfold Apart at h1 ⊢
  cases cb <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc
  · rw [own_toNat hp (by omega)]; omega
  · rw [ret_toNat hp (by omega)]; omega

theorem Frame.store (hp : C.Pre) {m m' : W.Mem} (hf : C.Frame m) {c : Bool × Nat} (hc : C.legal c) {v : UInt64}
    (hs : W.store m (C.addr c) v = some m') : C.Frame m' := by
  have ho := hf.ok _ (addr_writable hp hc)
  refine ⟨fun w b hk => ?_, fun b h => W.keep_ok ho hs (hf.ok b h), fun b h => W.keep_own ho hs (hf.own b h)⟩
  rw [W.far ho hs (kept_apart hp hc hk)]
  exact hf.loads w b hk

theorem Rel.store (hp : C.Pre) {σ : Sy} {R : Regs} {m m' : W.Mem} (h : Rel C ρ σ R m) {c : Bool × Nat} (hc : C.legal c)
    {v : UInt64} (hs : W.store m (C.addr c) v = some m') : Rel C ρ (σ.drop c 8) R m' := by
  refine ⟨h.len, h.regs, fun x hx => ?_, h.frame.store hp hc hs⟩
  simp only [Sy.drop, List.mem_filter] at hx
  obtain ⟨hl, hv⟩ := h.cells x hx.1
  refine ⟨hl, ?_⟩
  rw [W.far (w := .b8) (h.frame.ok _ (addr_writable hp hc)) hs (cells_apart hp (n := 8) (by decide) (by unfold Ctx.legal at hc; split at hc <;> simp_all) hl hx.2)]
  exact hv

theorem Rel.put (hp : C.Pre) {σ : Sy} {R : Regs} {m m' : W.Mem} (h : Rel C ρ σ R m) {c : Bool × Nat} (hc : C.legal c)
    {t : T} (hs : W.store m (C.addr c) (t.den ρ) = some m') : Rel C ρ (σ.put c t) R m' := by
  have hd := h.store hp hc hs
  refine ⟨hd.len, hd.regs, fun x hx => ?_, hd.frame⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hc, W.self (h.frame.ok _ (addr_writable hp hc)) hs⟩
  · exact hd.cells x hx

end Trjitt.Decompile.Udiv128
