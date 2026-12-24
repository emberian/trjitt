-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Exec
import Trjitt.Decompile.Udiv128Mk
import Trjitt.Ir.PassBase

/-!
# Symbolic states stand for machine states

`Certified p sys f s`: called with its arguments, the function at `f` returns what `s` says, after at most
`s.bound` instructions, and changes no byte but its output and its own frames. `Rel` relates a symbolic state
to a state of the reference semantics inside such a call.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

/-! ## The contract of a function -/

def bump (p : VerifiedProgram) : UInt64 := callFrameBump p.version p.cfg

/-- Where an access of `len` bytes lands in the stack region. -/
def stackAt (cfg : AgaveConfig) (m : GuestMem) (a len : UInt64) : Option Nat :=
  if !cfg.enableStackFrameGaps then m.stack.offsetOf a len else m.stack.offsetOfGapped cfg.stackFrameSize a len

/-- The 4096 bytes below `top` are stack that can be written. -/
def FrameOk (cfg : AgaveConfig) (m : GuestMem) (top : UInt64) : Prop :=
  m.stack.writable = true ∧ ∀ o, o + 8 ≤ 4096 → (stackAt cfg m (top - 4096 + UInt64.ofNat o) 8).isSome

/-- `n` bytes from `b` on do not touch the function's `d + 1` frames. -/
def OffFrames (p : VerifiedProgram) (d : Nat) (sp : UInt64) (b : UInt64) (n : Nat) : Prop :=
  b.toNat + n ≤ sp.toNat - 4096 ∨ sp.toNat + d * (bump p).toNat ≤ b.toNat

/-- At entry: `d` more frames fit below, `len` bytes at r1 take the output and lie outside the frames. -/
structure Pre (p : VerifiedProgram) (d len : Nat) (s : VmState) : Prop where
  size : s.regs.size = 11
  ext : s.mem.extRegions = #[]
  low : 4096 ≤ (s.getReg 10).toNat
  high : (s.getReg 10).toNat + d * (bump p).toNat < 2 ^ 64
  frames : ∀ i, i ≤ d → FrameOk p.cfg s.mem (s.getReg 10 + UInt64.ofNat (i * (bump p).toNat))
  room : s.frames.size + d < p.cfg.maxCallDepth
  fits : (s.getReg 1).toNat + len ≤ 2 ^ 64 ∨ len = 0
  out : ∀ o, o + 8 ≤ len → Writable p.cfg s.mem (s.getReg 1 + UInt64.ofNat o) 8
  apart : len = 0 ∨ OffFrames p d (s.getReg 10) (s.getReg 1) len

/-- `b` and `n` bytes on are outside what the function may write. -/
def Kept (p : VerifiedProgram) (d len : Nat) (s : VmState) (b : UInt64) (n : Nat) : Prop :=
  (len = 0 ∨ Apart b n (s.getReg 1) len) ∧ OffFrames p d (s.getReg 10) b n

/-- What stays as it was. -/
structure Frame (p : VerifiedProgram) (d len : Nat) (s : VmState) (m : GuestMem) : Prop where
  loads : ∀ w b, Kept p d len s b w.bytes.toNat → m.loadWithCfg p.cfg w b = s.mem.loadWithCfg p.cfg w b
  layout : MemLayoutEq s.mem m
  ext : m.extRegions = #[]
  writable : ∀ b len, Writable p.cfg s.mem b len → Writable p.cfg m b len

def Spec.len (s : Spec) : Nat := if s.regs then 0 else s.kind.outLen

/-- Argument `i` of a call. -/
def Spec.arg (s : Spec) (st : VmState) (i : Nat) : UInt64 := st.regs[(if s.regs then 1 else 2) + i]!

/-- The words a function returns. -/
def Kind.words : Kind → UInt64 → UInt64 → UInt64 → UInt64 → List UInt64
  | .mul, a, b, c, d => [lowW (nat2 a b * nat2 c d), highW (nat2 a b * nat2 c d)]
  | .shl, a, b, c, _ => [Fn.shlLo.eval a c 0 0, Fn.shlHi.eval a b c 0]
  | .shr, a, b, c, _ => [Fn.shrLo.eval a b c 0, Fn.shrHi.eval b c 0 0]
  | .divmod, a, b, c, d =>
    [lowW (nat2 a b / nat2 c d), highW (nat2 a b / nat2 c d), lowW (nat2 a b % nat2 c d), highW (nat2 a b % nat2 c d)]
  | .div, a, b, c, d => [lowW (nat2 a b / nat2 c d), highW (nat2 a b / nat2 c d)]
  | .rem, a, b, c, d => [lowW (nat2 a b % nat2 c d), highW (nat2 a b % nat2 c d)]

def Spec.words (s : Spec) (st : VmState) : List UInt64 := s.kind.words (s.arg st 0) (s.arg st 1) (s.arg st 2) (s.arg st 3)

/-- The divisor, where there is one, is not zero. -/
def Spec.ok (s : Spec) (st : VmState) : Prop := s.kind.divides = true → nat2 (s.arg st 2) (s.arg st 3) ≠ 0

/-- The function returned the words `w`. -/
structure Post (p : VerifiedProgram) (s : Spec) (w : List UInt64) (st t : VmState) : Prop where
  shape : t = { st with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames, mem := t.mem }
  size : t.regs.size = 11
  frame : Frame p s.depth s.len st t.mem
  inRegs : s.regs = true → w = [t.getReg 0, t.getReg 1]
  inMem : s.regs = false → ∀ i x, w[i]? = some x →
    t.mem.loadWithCfg p.cfg .b8 (st.getReg 1 + UInt64.ofNat (8 * i)) = some x

/-- **What a certificate says of a function**, for every state at its entry inside a call. -/
def Certified (p : VerifiedProgram) (sys : SyscallHandler) (f : Nat) (s : Spec) : Prop :=
  ∀ st, st.pc = f → 0 < st.frames.size → Pre p s.depth s.len st → s.ok st → Budget st s.bound →
    ∃ n t, n ≤ s.bound ∧ Reaches p sys st n t ∧ Returned st t ∧ t.cu = st.cu - Int64.ofInt n ∧ Post p s (s.words st) st t

/-! ## Memory -/

theorem readU32_low (d : ByteArray) (o : Nat) : (readU32LE d o).toUInt64 = readU64LE d o &&& 0xFFFFFFFF := by
  unfold readU64LE
  generalize readU32LE d o = lo
  generalize readU32LE d (o + 4) = hi
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
  have hm : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
    rw [show (0xFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [h]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  rw [show (0xFFFFFFFF : UInt64).toBitVec = 0xFFFFFFFF#64 from rfl, hm]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32]
    exact fun _ => BitVec.getLsbD_of_ge _ _ (by omega)

theorem stackAt_narrow {cfg : AgaveConfig} {m : GuestMem} {a : UInt64} {o : Nat} (h : stackAt cfg m a 8 = some o) :
    stackAt cfg m a 4 = some o := by
  have flat : ∀ {o}, m.stack.offsetOf a 8 = some o → m.stack.offsetOf a 4 = some o := by
    intro o h
    unfold MemRegion.offsetOf at h ⊢
    simp only [show (8 : UInt64).toNat = 8 from rfl, show (4 : UInt64).toNat = 4 from rfl] at h ⊢
    split at h
    · rename_i hg
      rw [ite_eq_left hg]
      split at h
      · cases h; rw [ite_eq_left (by omega)]
      · cases h
    · cases h
  unfold stackAt at h ⊢
  split at h
  · rename_i hg; rw [ite_eq_left hg]; exact flat h
  · rename_i hg
    rw [ite_eq_right hg]
    unfold MemRegion.offsetOfGapped at h ⊢
    split at h
    · rename_i hz; rw [ite_eq_left hz]; exact flat h
    · rename_i hz
      rw [ite_eq_right hz]
      split at h
      · rename_i hv
        rw [ite_eq_left hv]
        simp only [show (8 : UInt64).toNat = 8 from rfl, show (4 : UInt64).toNat = 4 from rfl, Bool.or_eq_true,
          beq_iff_eq, decide_eq_true_eq] at h ⊢
        split at h
        · cases h
        · rename_i hc
          rw [ite_eq_right (by omega)]
          split at h
          · cases h; rw [ite_eq_left (by omega)]
          · cases h
      · cases h

theorem stack_load {cfg : AgaveConfig} {m : GuestMem} (he : m.extRegions = #[]) {w : MemWidth} {a : UInt64} {o : Nat}
    (h : stackAt cfg m a w.bytes = some o) : m.loadWithCfg cfg w a = some (readAt w m.stack.data o) := by
  rw [load_eq he]
  unfold locate
  unfold stackAt at h
  split at h <;> rename_i hg
  · rw [ite_eq_left hg, h]; rfl
  · rw [ite_eq_right hg, h]; rfl

/-- The low half of a word of the stack is a load of four bytes. -/
theorem load_low {cfg : AgaveConfig} {m : GuestMem} (he : m.extRegions = #[]) {a v : UInt64}
    (hs : (stackAt cfg m a 8).isSome) (h : m.loadWithCfg cfg .b8 a = some v) :
    m.loadWithCfg cfg .b4 a = some (v &&& 0xFFFFFFFF) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  rw [stack_load he (w := .b8) ho] at h
  cases h
  rw [stack_load he (w := .b4) (stackAt_narrow ho)]
  exact congrArg some (readU32_low _ _)

theorem stack_writable {cfg : AgaveConfig} {m : GuestMem} {a : UInt64} (hw : m.stack.writable = true)
    (hs : (stackAt cfg m a 8).isSome) : Writable cfg m a 8 := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨.stack, o, ?_, hw⟩
  unfold locate
  unfold stackAt at ho
  split at ho <;> rename_i hg
  · rw [ite_eq_left hg, ho]
  · rw [ite_eq_right hg, ho]

theorem stackAt_layout {cfg : AgaveConfig} {m m' : GuestMem} (h : MemLayoutEq m m') (a len : UInt64) :
    stackAt cfg m' a len = stackAt cfg m a len := by
  obtain ⟨h1, h2, -⟩ := h
  unfold stackAt MemRegion.offsetOfGapped MemRegion.offsetOf
  rw [← h1, ← h2]

theorem FrameOk.keep {cfg : AgaveConfig} {m m' : GuestMem} {top : UInt64} (h : MemLayoutEq m m') (hf : FrameOk cfg m top) :
    FrameOk cfg m' top :=
  ⟨by rw [← h.2.2.1]; exact hf.1, fun o ho => by rw [stackAt_layout h]; exact hf.2 o ho⟩

/-! ## The relation -/

/-- What one run is about: the program, the function's frames below its own, its output bytes and the state at
its entry. -/
structure Ctx where
  p : VerifiedProgram
  d : Nat
  len : Nat
  s0 : VmState

/-- The address of a cell. -/
def Ctx.addr (C : Ctx) (c : Bool × Nat) : UInt64 :=
  if c.1 then C.s0.getReg 1 + UInt64.ofNat c.2 else C.s0.getReg 10 - 4096 + UInt64.ofNat c.2

def Ctx.legal (C : Ctx) (c : Bool × Nat) : Prop := if c.1 then c.2 + 8 ≤ C.len else c.2 + 8 ≤ 4096

structure Rel (C : Ctx) (ρ : Nat → UInt64) (σ : Sy) (R : Regs) (m : GuestMem) : Prop where
  len : σ.regs.length = 11
  regs : ∀ i t, σ.reg i = some t → R.get i = t.den ρ
  cells : ∀ x ∈ σ.cells, C.legal x.1 ∧ m.loadWithCfg C.p.cfg .b8 (C.addr x.1) = some (x.2.den ρ)
  frame : Frame C.p C.d C.len C.s0 m

/-- The variables for the frame pointer and the address of the output. -/
structure Base (C : Ctx) (ρ : Nat → UInt64) : Prop where
  sp : ρ 0 = C.s0.getReg 10
  ret : C.len ≠ 0 → ρ 1 = C.s0.getReg 1

variable {C : Ctx} {ρ : Nat → UInt64}

theorem Rel.pc {σ : Sy} {R : Regs} {m : GuestMem} (h : Rel C ρ σ R m) (pc : Nat) : Rel C ρ { σ with pc } R m :=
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

theorem Rel.set {σ : Sy} {R : Regs} {m : GuestMem} (h : Rel C ρ σ R m) (r : Nat) {t : Option T} {v : UInt64}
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
    (h : place len n t = some c) : t.den ρ = C.addr c ∧ if c.1 then c.2 + n ≤ len else c.2 + n ≤ 4096 := by
  have own : ∀ z : UInt64, z + ρ 0 = C.s0.getReg 10 - 4096 + UInt64.ofNat (z + 4096).toNat := by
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

theorem own_toNat (hp : Pre C.p C.d C.len C.s0) {o : Nat} (h : o ≤ 4096) :
    (C.addr (false, o)).toNat = (C.s0.getReg 10).toNat - 4096 + o := by
  have := hp.low
  have := (C.s0.getReg 10).toNat_lt
  simp only [Ctx.addr, Bool.false_eq_true, ↓reduceIte]
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hp.low),
    UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega), show (4096 : UInt64).toNat = 4096 from rfl]
  omega

theorem ret_toNat (hp : Pre C.p C.d C.len C.s0) {o : Nat} (h : o < C.len) :
    (C.addr (true, o)).toNat = (C.s0.getReg 1).toNat + o := by
  have := hp.fits
  simp only [Ctx.addr, ↓reduceIte]
  have hl := (C.s0.getReg 1).toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega)]
  omega

/-- Cells that do not overlap have addresses apart. -/
theorem cells_apart (hp : Pre C.p C.d C.len C.s0) {c x : Bool × Nat} {n : Nat} (hn : 0 < n)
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

theorem addr_writable (hp : Pre C.p C.d C.len C.s0) {c : Bool × Nat} (hc : C.legal c) :
    Writable C.p.cfg C.s0.mem (C.addr c) 8 := by
  obtain ⟨cb, co⟩ := c
  unfold Ctx.legal at hc
  cases cb
  · have hf := hp.frames 0 (Nat.zero_le _)
    simp only [Nat.zero_mul, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hf
    exact stack_writable hf.1 (hf.2 co (by simpa using hc))
  · exact hp.out co (by simpa using hc)

/-- What a store to a cell keeps. -/
theorem kept_apart (hp : Pre C.p C.d C.len C.s0) {c : Bool × Nat} (hc : C.legal c) {b : UInt64} {n : Nat}
    (hk : Kept C.p C.d C.len C.s0 b n) : Apart (C.addr c) 8 b n := by
  obtain ⟨cb, co⟩ := c
  obtain ⟨h1, h2⟩ := hk
  have hlow := hp.low
  unfold Ctx.legal at hc
  unfold OffFrames at h2
  unfold Apart at h1 ⊢
  cases cb <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc
  · rw [own_toNat hp (by omega)]; omega
  · rw [ret_toNat hp (by omega)]; omega

theorem Frame.store (hp : Pre C.p C.d C.len C.s0) {m m' : GuestMem} (hf : Frame C.p C.d C.len C.s0 m) {c : Bool × Nat} (hc : C.legal c) {v : UInt64}
    (hs : m.storeWithCfg C.p.cfg .b8 (C.addr c) v = some m') : Frame C.p C.d C.len C.s0 m' := by
  have hl := store_layout hf.ext hs
  refine ⟨fun w b hk => ?_, memLayoutEq_trans hf.layout hl.1, hl.2, fun b l h => Writable.store hf.ext hs (hf.writable b l h)⟩
  rw [load_store_apart hf.ext hs (kept_apart hp hc hk)]
  exact hf.loads w b hk

theorem Rel.store (hp : Pre C.p C.d C.len C.s0) {σ : Sy} {R : Regs} {m m' : GuestMem} (h : Rel C ρ σ R m) {c : Bool × Nat} (hc : C.legal c)
    {v : UInt64} (hs : m.storeWithCfg C.p.cfg .b8 (C.addr c) v = some m') : Rel C ρ (σ.drop c 8) R m' := by
  refine ⟨h.len, h.regs, fun x hx => ?_, h.frame.store hp hc hs⟩
  simp only [Sy.drop, List.mem_filter] at hx
  obtain ⟨hl, hv⟩ := h.cells x hx.1
  refine ⟨hl, ?_⟩
  rw [load_store_apart (w := .b8) (w' := .b8) h.frame.ext hs (cells_apart hp (n := 8) (by decide) hc hl hx.2)]
  exact hv

theorem Rel.put (hp : Pre C.p C.d C.len C.s0) {σ : Sy} {R : Regs} {m m' : GuestMem} (h : Rel C ρ σ R m) {c : Bool × Nat} (hc : C.legal c)
    {t : T} (hs : m.storeWithCfg C.p.cfg .b8 (C.addr c) (t.den ρ) = some m') : Rel C ρ (σ.put c t) R m' := by
  have hd := h.store hp hc hs
  refine ⟨hd.len, hd.regs, fun x hx => ?_, hd.frame⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hc, Trjitt.Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ hs⟩
  · exact hd.cells x hx

end Trjitt.Decompile.Udiv128
